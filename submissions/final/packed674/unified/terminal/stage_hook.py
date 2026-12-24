"""Turn the standalone final driver into the post-go entry used by each CPU tier."""
from pathlib import Path
import sys

path = Path(sys.argv[1])
workers = 8 if sys.argv[2:] in (["fast11"], ["fast12"], ["fast17"], ["fast18"]) else 4
src = path.read_text()
start = src.index("fn main() {")
end = src.index("    let a = hex(")
assert src.count('println!("ready")') == 1
assert src.count('println!("done")') == 1
path.write_text(src[:start] + '''fn main() { unified_step() }

// The legacy driver has already read go and has not read the leaf,
// started its previous-proof job, connected to the service or signed.
#[unsafe(no_mangle)]
pub extern "C" fn unified_step() {
    // All ordinary signed files are shorter. A matching length selects
    // the full checkpoint parser, including both signature checks.
    match std::fs::metadata("prev.bin") {
        Ok(meta) if meta.len() == 613952 => (),
        Ok(_) => return,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return,
        Err(e) => panic!("prev.bin metadata: {e}"),
    }
    let setup = PathBuf::from(std::env::var_os("RF_SETUP").unwrap());
    let vk = hex(&std::fs::read_to_string("vk.hex").unwrap());
    parallel::set_num_threads(''' + str(workers) + ''');
    parallel::init();
''' + src[end:].rstrip().removesuffix("}") + '''    std::process::exit(0);
}
''')
