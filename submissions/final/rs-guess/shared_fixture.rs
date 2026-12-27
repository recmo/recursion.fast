// Development fixture only. Verify a signed intermediate, then produce an
// unsigned terminal and its complete query log under a fixed test oracle.
fn main() {
    let args: Vec<_> = std::env::args_os().collect();
    let j = format::from_file(&std::fs::read(&args[1]).unwrap()).unwrap();
    let out = PathBuf::from(&args[2]);
    let key = hex(args[3].to_str().unwrap());
    let vk = j.pi[72..104].try_into().unwrap();
    let stmt = node_stmt(&j.pi[8..40].try_into().unwrap(), &j.pi[40..72].try_into().unwrap());
    assert!(format::sig_ok(&vk, &format::trace_digest(&j.tr), &j.sig));
    parallel::set_num_threads(8);
    parallel::init();
    oracle::install(Box::new(oracle::Local::keyed(&key)));
    let (pi,tr) = terminal::prove(oracle::get(), &j, vk, stmt, include_bytes!("terminal/matrix.bin"));
    for (q,a) in &tr { assert_eq!(oracle::get().ask(q), *a); }
    std::fs::write(out.join("vk.bin"), vk).unwrap();
    std::fs::write(out.join("statement.bin"), stmt).unwrap();
    std::fs::write(out.join("terminal.bin"), &pi).unwrap();
    let bytes = format::to_file_prefix(&[], &tr);
    std::fs::write(out.join("terminal.trace"), &bytes[16..]).unwrap();
    println!("{} proof bytes, {} queries",pi.len(),tr.len());
}
