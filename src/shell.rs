use crate::helper::DynError;
use nix::{
    libc,
    sys::{
        signal::{SigHandler, Signal, killpg, signal},
        wait::{WaitPidFlag, WaitStatus, waitpid},
    },
    unistd::{self, ForkResult, Pid, dup2, execvp, fork, pipe, setpgid, tcgetpgrp, tcsetpgrp},
};
use rustyline::{error::ReadlineError, Editor};
use signal_hook::{consts::*, iterator::Signals};
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    ffi::CString,
    mem::replace,
    path::PathBuf,
    process::exit,
    sync::mpsc::{channel, sync_channel, Receiver, Sender, SyncSender},
    thread,
};

// worker thread が受信する message type
enum WorkerMsg {
    Signal(i32),        // receive signal
    Cmd(String),        // command input
}

// main thread が受信する message type
enum ShellMsg {     
    Continue(i32),      // continue signal reading
    Quit(i32),          // quit shell
}

// f: systemcall を呼び出す関数 => 結果が EINTR (割り込み発生) なら再度実行
fn syscall<F, T>(f: F) -> Result<T, nix::Error>
where
    F: Fn() -> Result<T, nix::Error>,
{
    loop {
        match f() {
            Err(nix::Error::EINTR) => (),   // retry
            result => return result,
        }
    }
}

// ドロップ時にクロージャ f を呼び出す型: ファイルデスクリプタのクローズ処理用
struct CleanUp<F> 
where F: Fn(), 
{
    f: F
}

impl<F> Drop for CleanUp<F> 
where F: Fn(),
{
    fn drop(&mut self) {
        (self.f)()
    }
}


// main thread 
#[derive(Debug)]
pub struct Shell {
    logfile: String,
}

impl Shell {
    pub fn new(logfile: &str) -> Self {
        Shell {
            logfile: logfile.to_string(),
        }
    }

    pub fn run(&self) -> Result<(), DynError> {
        // signal の挙動の変更
        unsafe { signal(Signal::SIGTTOU, SigHandler::SigIgn).unwrap() };
        
        // rustyline::Editor を利用して標準入力から logfile を読み込む
        let mut rl = Editor::<()>::new()?;
        if let Err(e) = rl.load_history(&self.logfile) {
            eprintln!("myshell: failed loading history file: {e}");
        }

        // generating channel, threads
        let (worker_tx, worker_rx) = channel();
        let (shell_tx, shell_rx) = sync_channel(0);
        spawn_sig_handler(worker_tx.clone())?;          // signal_handler thread activation
        Worker::new().spawn(worker_rx, shell_tx);       // worker thread activation

        let exit_val;       // 終了コード (shell の終了時用)
        let mut prev = 0;   // 直前に終了したプロセスの終了コード

        loop {      // main の無限ループ
            // 一行読み込んで、worker thread に送信
            let face = if prev == 0 {
                '\u{1F642}' 
            } else {
                '\u{1F480}'
            };
            match rl.readline(&format!("myshell {face} %> ")) {
                Ok(line) => {       // コマンドの読み込みに成功
                    let line_trimmed = line.trim();     // 行頭と行末の空白を削除
                    if line_trimmed.is_empty() {
                        continue;       // 再読み込み
                    } else {
                        rl.add_history_entry(line_trimmed);
                    }

                    // worker thread にコマンドを送信 -> 完了するまで待機
                    worker_tx.send(WorkerMsg::Cmd(line)).unwrap();
                    match shell_rx.recv().unwrap() {    // recv(): 待機
                        ShellMsg::Continue(n) => prev = n,
                        ShellMsg::Quit(n) => {      // Exit Shell
                            exit_val = n;
                            break;
                        }
                    }
                }

                // 割り込み発生 => エラーを発して再実行
                Err(ReadlineError::Interrupted) => eprintln!("myshell: to quit shell, press Ctrl+d"),
                
                // Ctrl+d 入力 => EOF 入力 => exit コマンドを worker thread に送信 => 返答を受信後終了
                Err(ReadlineError::Eof) => {
                    worker_tx.send(WorkerMsg::Cmd("exit".to_string())).unwrap();
                    match shell_rx.recv().unwrap() {
                        ShellMsg::Quit(n) => {      // 必ず Quit が返信されるはず
                            exit_val = n;
                            break;
                        }
                        _ => panic!("failed to exit"),
                    }
                }

                // 何らかのエラー => 強制終了
                Err(e) => {
                    eprintln!("myshell: reading error\n{e}");
                    exit_val = 1;
                    break;
                }
            }
        }

        if let Err(e) = rl.append_history(&self.logfile) {
            eprintln!("myshell: failed to write to history file: {e}");
        }
        exit(exit_val);
    }
}

// signal_handler thread 
fn spawn_sig_handler(tx: Sender<WorkerMsg>) -> Result<(), DynError> {
    // SIGINT, SIGTSTP, SIGCHLD を受信し、インスタンス生成
    // SIGINT: Ctrl+c
    // SIGTSTP: Ctrl+z
    // SIGCHLD: 子プロセスの状態変化を通知
    let mut signals = Signals::new(&[SIGINT, SIGTSTP, SIGCHLD])?;
    thread::spawn(move || {
        for sig in signals.forever() {
            tx.send(WorkerMsg::Signal(sig)).unwrap();   // worker thread に転送
        }
    });

    Ok(())
}

#[derive(Debug, PartialEq, Eq, Clone)]
enum ProcState {
    Run,
    Stop,
}

#[derive(Debug, Clone)]
struct ProcInfo {
    state: ProcState,
    pgid: Pid,      // process group id
}

// worker thread の型
#[derive(Debug)]
struct Worker {
    exit_val: i32,      // 最後に終了したプロセスの終了コード
    fg: Option<Pid>,    // フォアグラウンドの pgid 
    jobs: BTreeMap<usize, (Pid, String)>,               // 辞書: job id -> (pgid, command) 
    pgid_to_pids: HashMap<Pid, (usize, HashSet<Pid>)>,  // 辞書: pgid -> (job id, process id)
    pid_to_info: HashMap<Pid, ProcInfo>,                // 辞書: process id -> pgid
    shell_pgid: Pid,    // shell の pgid
}

impl Worker {
    fn new() -> Self {
        Worker {
            exit_val: 0,
            fg: None,       // フォアグラウンドは shell 自身
            jobs: BTreeMap::new(),
            pgid_to_pids: HashMap::new(),
            pid_to_info: HashMap::new(),
            // shell のプロセスグループ ID 取得
            // ファイルデスクリプタ (libc::STDIN_FILENO) に対応しているプロセスグループ ID 取得 
            shell_pgid: tcgetpgrp(libc::STDIN_FILENO).unwrap(),
        }
    }

    fn spawn(mut self, worker_rx: Receiver<WorkerMsg>, shell_tx: SyncSender<ShellMsg>) {
        thread::spawn(move || {
            for msg in worker_rx.iter() {       // worker_rx からメッセージを受信
                match msg {
                    WorkerMsg::Cmd(line) => {       // コマンド実行メッセージの場合
                        match parse_cmd(&line) {        // メッセージを parse
                            Ok(cmd) => {
                                if self.built_in_cmd(&cmd, &shell_tx) {     // 組み込みコマンドならば実行
                                    continue;   // 終了後は shell からの入力を再開
                                }

                                // 組み込みコマンドでない場合は外部プログラム(子プロセス)を実行
                                if !self.spawn_child(&line, &cmd) {     // 子プロセス生成に失敗した場合
                                    // shell からの入力を再開
                                    shell_tx.send(ShellMsg::Continue(self.exit_val)).unwrap();
                                }
                            }
                            Err(e) => {
                                eprintln!("myshell: {e}");      // parse に失敗 -> error 通知
                                // shell からの入力を再開
                                shell_tx.send(ShellMsg::Continue(self.exit_val)).unwrap();
                            }
                        }
                    }
                    WorkerMsg::Signal(SIGCHLD) => {
                        self.wait_child(&shell_tx);     // 子プロセスの状態変化を管理
                    }
                    _ => (),    // 無視
                }
            }
        });
    }

    fn built_in_cmd(&mut self, cmd: &[(&str, Vec<&str>)], shell_tx: &SyncSender<ShellMsg>) -> bool {
        if cmd.len() > 1 {      // 組み込みコマンドのパイプは非対応
            return false;
        } 

        match cmd[0].0 {
            "exit" => self.run_exit(&cmd[0].1, shell_tx),
            "jobs" => self.run_jobs(shell_tx),
            "fg" => self.run_fg(&cmd[0].1, shell_tx),
            "cd" => self.run_cd(&cmd[0].1, shell_tx),
            _ => false, 
        }
    }

    fn run_exit(&mut self, args: &[&str], shell_tx: &SyncSender<ShellMsg>) -> bool {
        // 実行中の job がある場合は終了しない
        if !self.jobs.is_empty() {
            eprintln!("ジョブが実行中なので終了できません");
            self.exit_val = 1;      // 失敗
            shell_tx.send(ShellMsg::Continue(self.exit_val)).unwrap();  // shell 再開
            return true;
        }

        let exit_val = if let Some(s) = args.get(1) {
            if let Ok(n) = (*s).parse::<i32>() {
                n
            } else {    // 終了コード取得失敗
                eprintln!("{s} is invalid argument");
                self.exit_val = 1;      // 失敗
                shell_tx.send(ShellMsg::Continue(self.exit_val)).unwrap();      // shell 再開
                return true;
            }
        } else {
            self.exit_val
        };

        shell_tx.send(ShellMsg::Quit(exit_val)).unwrap();       // shell 終了
        
        return true;
    }

    // process group が実行中か停止中か表示
    fn run_jobs(&mut self, shell_tx: &SyncSender<ShellMsg>) -> bool {
        for (job_id, (pgid, cmd)) in &self.jobs {
            // process group がすべて停止中か？
            let state = if self.is_group_stop(*pgid).unwrap() {
                "停止中"
            } else {
                "実行中"
            };
            println!("[{job_id}] {state}\t{cmd}");
        }
        self.exit_val = 0;      // 成功
        shell_tx.send(ShellMsg::Continue(self.exit_val)).unwrap();
        return true;
    }

    fn run_fg(&mut self, args: &[&str], shell_tx: &SyncSender<ShellMsg>) -> bool {
        self.exit_val = 1;      // そのままならば失敗

        if args.len() < 2 {
            eprintln!("usage: fg (number)");
            shell_tx.send(ShellMsg::Continue(self.exit_val)).unwrap();      // shell 再開
            return true;
        }

        if let Ok(n) = args[1].parse::<usize>() {
            if let Some((pgid, cmd)) = self.jobs.get(&n) {      // job id 取得
                eprintln!("[{n}] 再開\t{cmd}");

                self.fg = Some(*pgid);
                tcsetpgrp(libc::STDIN_FILENO, *pgid).unwrap();      // foreground process に設定

                killpg(*pgid, Signal::SIGCONT).unwrap();        // job の実行を再開
                return true;
            }
        }

        eprintln!("{} というジョブは見つかりませんでした", args[1]);
        shell_tx.send(ShellMsg::Continue(self.exit_val)).unwrap();      // shell を再開
        return true;
    }

    // current directory 変更
    fn run_cd(&mut self, args: &[&str], shell_tx: &SyncSender<ShellMsg>) -> bool {
        let path = if args.len() == 1 {     // 引数なし -> home directory
            dirs::home_dir().or_else(|| Some(PathBuf::from("/"))).unwrap()
        } else {
            PathBuf::from(args[1])
        };

        if let Err(e) = std::env::set_current_dir(&path) {
            self.exit_val = 1;      // 失敗
            eprintln!("cd failed: {e}");
        } else {
            self.exit_val = 0;      // 成功
        }

        shell_tx.send(ShellMsg::Continue(self.exit_val)).unwrap();      // shell 再開
        return true;
    }

    fn spawn_child(&mut self, line: &str, cmd: &[(&str, Vec<&str>)]) -> bool {
        assert_ne!(cmd.len(), 0);   // コマンドが空でないか検査
        if cmd.len() > 2 {
            eprintln!("myshell: 3 つ以上のコマンドによるパイプはサポート外");
            return false;
        }

        // job id を取得
        let job_id = if let Some(id) = self.get_new_job_id() {
            id
        } else {
            eprintln!("myshell: too many shells to manage");
            return false;
        };

        // 2 つのコマンドが入力されていた場合は pipe を作成
        let mut input = None;   // 2 つ目のプロセスの標準入力
        let mut output = None;  // 1 つ目のプロセスの標準入力
        if cmd.len() == 2 {
            // pipe を作成
            let p = pipe().unwrap();
            input = Some(p.0);
            output = Some(p.1);
        }
        let cleanup_pipe = CleanUp {    // 作成した pipe のクローズ時処理
            f: || {
                if let Some(fd) = input {
                    syscall(|| unistd::close(fd)).unwrap();
                }
                if let Some(fd) = output {
                    syscall(|| unistd::close(fd)).unwrap();
                }
            },
        };

        // 1 つ目のプロセスを生成
        let pgid;
        match fork_exec(Pid::from_raw(0), cmd[0].0, &cmd[0].1, None, output) {
            Ok(child) => {
                pgid = child;
            }
            Err(e) => {
                eprintln!("myshell: process creation error: {e}");
                return false;
            }
        }

        let info = ProcInfo {
            state: ProcState::Run,
            pgid,
        };
        let mut pids = HashMap::new();
        pids.insert(pgid, info.clone());

        // 2 つ目のプロセスを生成
        if cmd.len() == 2 {
            match fork_exec(pgid, cmd[1].0, &cmd[1].1, input, None) {
                Ok(child) => {
                    pids.insert(child, info);
                }
                Err(e) => {
                    eprintln!("myshell: process creation error: {e}");
                    return false;
                }
            }
        }

        std::mem::drop(cleanup_pipe);   // pipe をクローズ
        self.fg = Some(pgid);
        self.insert_job(job_id, pgid, pids, line);
        tcsetpgrp(libc::STDIN_FILENO, pgid).unwrap();

        return true;
    }

    // waitpid は子プロセスの状態を取得し、終了したプロセスのリソースを解放する
    fn wait_child(&mut self, shell_tx: &SyncSender<ShellMsg>) {
        // WUNTRACED:: 子プロセス停止
        // WNOHANG:: ノンブロッキングな waitpid の呼び出しフラグ
        //      ブロッキング呼び出しを行うと、子プロセスの状態が変化するまで待機状態となる
        //      ノンブロッキングの場合は即座に return する
        // WCONTINUED:: 実行再開
        // のいずれかを検知する
        let flag = Some(WaitPidFlag::WUNTRACED | WaitPidFlag::WNOHANG | WaitPidFlag::WCONTINUED);
        loop {
            match syscall(|| waitpid(Pid::from_raw(-1), flag)) {    // -1: 任意の子プロセスの状態変化を検知
                Ok(WaitStatus::Exited(pid, status)) => {    // 子プロセスが終了
                    self.exit_val = status;
                    self.process_term(pid, shell_tx);
                }
                Ok(WaitStatus::Signaled(pid, sig, core)) => {   // 子プロセスがシグナルにより終了
                    eprintln!("\nmyshell: 子プロセスがシグナルにより終了{}: pid = {pid}, signal = {sig}", if core {"(core dump)"} else {""});
                    self.exit_val = sig as i32 + 128;
                    self.process_term(pid, shell_tx);
                }
                Ok(WaitStatus::Stopped(pid, _sig)) => {     // 子プロセスが停止
                    self.process_stop(pid, shell_tx);
                }
                Ok(WaitStatus::Continued(pid)) => {     // 停止した子プロセスが再開
                    self.process_continue(pid);
                }
                Ok(WaitStatus::StillAlive) => return,   // wait すべき子プロセスが存在しない
                Err(nix::Error::ECHILD) => return,      // 子プロセスが存在しない
                Err(e) => {                     // wait 失敗 -> 致命的なエラー
                    eprintln!("\nmyshell: wait() failed: {e}");
                    exit(1);
                }

                #[cfg(any(target_os = "linux", target_os = "android"))]
                Ok(WaitStatus::PtraceEvent(pid, _, _) | WaitStatus::PtraceSyscall(pid)) => {
                    self.process_stop(pid, shell_tx);
                }
            }
        }
    }

    // プロセスを終了: id を削除 + フォアグラウンドプロセスを shell に設定
    fn process_term(&mut self, pid: Pid, shell_tx: &SyncSender<ShellMsg>) {
        if let Some((job_id, pgid)) = self.remove_pid(pid) {
            self.manage_job(job_id, pgid, shell_tx);    // フォアグラウンドプロセスを shell に設定
        }
    }

    // プロセスを停止
    fn process_stop(&mut self, pid: Pid, shell_tx: &SyncSender<ShellMsg>) {
        self.set_pid_state(pid, ProcState::Stop);
        let pgid = self.pid_to_info.get(&pid).unwrap().pgid;
        let job_id = self.pgid_to_pids.get(&pgid).unwrap().0;
        self.manage_job(job_id, pgid, shell_tx);        // フォアグラウンドプロセスを shell に設定
    }

    // プロセス再開
    fn process_continue(&mut self, pid: Pid) {
        self.set_pid_state(pid, ProcState::Run);
    }

    // job_id, pgid: 状態に変化のあった job と process group
    // フォアグラウンドプロセスが空 or すべて停止中 -> shell をフォアグラウンドに設定
    fn manage_job(&mut self, job_id: usize, pgid: Pid, shell_tx: &SyncSender<ShellMsg>) {
        let is_foreground = self.fg.map_or(false, |x| pgid == x);
        let line = &self.jobs.get(&job_id).unwrap().1;
        if is_foreground {
            // 状態が変化したプロセスがフォアグラウンド -> そのまま
            if self.is_group_empty(pgid) {      // foreground process が空 -> job 情報削除 + shell をフォアグラウンドに設定
                eprintln!("[{job_id}] terminated\t{line}");
                self.remove_job(job_id);
                self.set_shell_fg(shell_tx);
            } else if self.is_group_stop(pgid).unwrap() {   // foreground process がすべて停止中 -> shell をフォアグラウンドに設定
                eprintln!("[{job_id}] stopped\t{line}");
                self.set_shell_fg(shell_tx);
            }
        } else {
            if self.is_group_empty(pgid) {
                eprintln!("\n[{job_id}] ternimated\t{line}");
                self.remove_job(job_id);
            }
        }
    }

    // subroutines ////////////////////
    // process group のすべてが停止中
    fn is_group_stop(&self, pgid: Pid) -> Option<bool> {
        for pid in self.pgid_to_pids.get(&pgid)?.1.iter() {
            if self.pid_to_info.get(pid).unwrap().state == ProcState::Run {
                return Some(false);
            }
        }

        return Some(true);
    }

    fn is_group_empty(&self, pgid: Pid) -> bool {
        self.pgid_to_pids.get(&pgid).unwrap().1.is_empty()
    }

    // 新たな job id を設定
    fn get_new_job_id(&self) -> Option<usize> {
        for i in 0..=usize::MAX {
            if !self.jobs.contains_key(&i) {
                return Some(i)
            }
        }
        return None;
    }

    // プロセスの実行状態を設定し、以前の状態を返す
    // pid が存在しないプロセスの場合は None を返す
    fn set_pid_state(&mut self, pid: Pid, state: ProcState) -> Option<ProcState> {
        let info = self.pid_to_info.get_mut(&pid)?;
        Some(replace(&mut info.state, state))
    }

    fn set_shell_fg(&mut self, shell_tx: &SyncSender<ShellMsg>) {
        self.fg = None;     // shell がフォアグラウンド
        tcsetpgrp(libc::STDIN_FILENO, self.shell_pgid).unwrap();    // shell を設定
        shell_tx.send(ShellMsg::Continue(self.exit_val)).unwrap();      // shell の入力再開
    }

    // プロセスの情報を削除し、プロセスの所属する (job id, process group id) を返す
    // 存在しない場合は None を返す
    fn remove_pid(&mut self, pid: Pid) -> Option<(usize, Pid)> {
        let pgid = self.pid_to_info.get(&pid)?.pgid;
        let it = self.pgid_to_pids.get_mut(&pgid)?;
        it.1.remove(&pid);      // プロセスグループから pid を削除
        let job_id = it.0;
        Some((job_id, pgid))
    }

    // プロセスの情報と、関連するプロセスグループの情報を削除
    fn remove_job(&mut self, job_id: usize) {
        if let Some((pgid, _)) = self.jobs.remove(&job_id) {
            if let Some((_, pids)) = self.pgid_to_pids.remove(&pgid) {
                assert!(pids.is_empty());       // job を削除するときはプロセスグループは空でなければならない
            }
        }
    }

    // 新たな job 情報を追加
    fn insert_job(&mut self, job_id: usize, pgid: Pid, pids: HashMap<Pid, ProcInfo>, line: &str) {
        assert!(!self.jobs.contains_key(&job_id));      // job_id が使用されていないか確認
        self.jobs.insert(job_id, (pgid, line.to_string()));     // job 情報を追加

        // pgid_to_pids, pid_to_info 更新
        let mut procs = HashSet::new();
        for (pid, info) in pids {
            procs.insert(pid);
            assert!(!self.pid_to_info.contains_key(&pid));
            self.pid_to_info.insert(pid, info);
        }
        assert!(!self.pgid_to_pids.contains_key(&pgid));
        self.pgid_to_pids.insert(pgid, (job_id, procs));
    }
}

// command の parser
type CmdResult<'a> = Result<Vec<(&'a str, Vec<&'a str>)>, DynError>;
fn parse_cmd(line: &str) -> CmdResult {
    // '|' で分割
    let pipe_splitted_lines: Vec<&str> = line.split('|').collect();
    if pipe_splitted_lines.is_empty() {
        return Err("invalid command: empty command".into());
    }

    let mut result = Vec::new();
    for splitted_line in pipe_splitted_lines {
        // space で分割, empty command を無視
        let command: Vec<&str> = splitted_line.split_whitespace().filter(|cmd| !cmd.is_empty()).collect();
        let mut command_name = "";
        let mut args = Vec::new();
        for (n, cmd) in command.iter().enumerate() {
            if n == 0 {     // 最初の文字列はコマンド
                command_name = *cmd;
            }

            args.push(*cmd);    // コマンドの変数
        }
        result.push((command_name, args))
    }

    Ok(result)
}

// process group id を指定して fork + exec する
// if pgid == 0 then pgid = 子プロセスの process id
// input = Some(fd) then std_in = fd
// output = Some(fd) then std_out = fd 
fn fork_exec(pgid: Pid, filename: &str, args: &[&str], input: Option<i32>, output: Option<i32>) -> Result<Pid, DynError> {
    let filename = CString::new(filename).unwrap();
    let args: Vec<CString> = args.iter().map(|s| CString::new(*s).unwrap()).collect();

    match syscall(|| unsafe {fork()})? {    // fork() により子プロセス生成 返り値は子プロセスの process id
        // 親プロセスと子プロセスの process group id をそれぞれ設定
        ForkResult::Parent { child, .. } => { 
            setpgid(child, pgid).unwrap();      // 子プロセスの process group id を pgid に設定
            Ok(child)
        }
        ForkResult::Child => {
            setpgid(Pid::from_raw(0), pgid).unwrap();   // 子プロセスの process group id を pgid に設定

            if let Some(infd) = input {     // 標準入出力のセット
                syscall(|| dup2(infd, libc::STDIN_FILENO)).unwrap();
            }
            if let Some(outfd) = output {
                syscall(|| dup2(outfd, libc::STDOUT_FILENO)).unwrap();
            }
            for i in 3..=6 {        // 使わないファイルデスクリプタをクローズ
                let _ = syscall(|| unistd::close(i));
            }

            // exec で実行ファイルを実行
            // filename: path, args: コマンドライン引数
            match execvp(&filename, &args) {
                Err(_) => {
                    // fork 後は内部でメモリ確保を行う println! は使えない
                    unistd::write(libc::STDERR_FILENO, "invalid command\n".as_bytes()).ok();
                    exit(1);
                }
                Ok(_) => unreachable!(),
            }
        }
    }
}