"""Generate the terminal adapter against the pinned packed opening sources."""
from pathlib import Path
import shutil
import sys

here = Path(__file__).resolve().parent
src = Path(sys.argv[1]) / "crates"
dest = src / "r3typed/examples/joint_terminal"
dest.mkdir(parents=True, exist_ok=True)
for path in (src / "r3core/examples/packed674").glob("*.rs"):
    shutil.copyfile(path, dest / path.name)
for path in [here / f"{m}.rs" for m in ("stack", "typed", "claims")] + [here.parent / "rows.rs"]:
    shutil.copyfile(path, dest / path.name)
with (dest / "main.rs").open("a") as out:
    out.write("\nmod stack; mod typed; mod claims; mod rows;\n")
shared = (here.parent / "main.rs").read_text()
entry = (dest / "entry.rs").read_text()
entry = entry.replace("packed_begin(stack: *const u64", "packed_begin(stack: *mut u64")
at = entry.index("    let stack = unsafe { slice::from_raw_parts(stack, n)")
entry = entry[:at] + "    unsafe {joint_commit(stack,n,&hdr);}\n" + entry[at:]
tail = entry[entry.index("    let state = tr.state();\n    let opening"):].rstrip()
assert tail.endswith("}")
terminal = (here / "terminal.rs").read_text().replace("    // PACKED_TAIL",tail[:-1])
(dest / "entry.rs").write_text(entry + shared[shared.index("#[repr(C)]"):shared.index("// The two Vec")] + terminal)
