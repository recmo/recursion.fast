"""Write just the staged submission, with archive paths relative to the repository."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import tarfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("stage", type=Path)
args = parser.parse_args()
root = args.stage / "entry"
manifest = json.loads((args.stage / "manifest.json").read_text())
if manifest["diagnostic"] or manifest["root"] != "Solution":
    raise SystemExit("Expected a candidate stage")
files = sorted(p for p in root.rglob("*") if p.is_file())
if any(p.is_symlink() for p in root.rglob("*")):
    raise SystemExit("Symlinks cannot be included")
digests = {str(f.relative_to(root)): hashlib.sha256(f.read_bytes()).hexdigest() for f in files}
if digests != manifest["entry_sha256"]:
    raise SystemExit("Stage differs from the assembly manifest")
dest = args.stage / "packed674-final.tar.gz"
with dest.open("wb") as out, gzip.GzipFile(filename="", mode="wb", fileobj=out, mtime=0) as gz:
    with tarfile.open(fileobj=gz, mode="w|") as archive:
        for path in files:
            name = "submissions/final/" + path.relative_to(root).as_posix()
            header = tarfile.TarInfo(name)
            header.size = path.stat().st_size
            with path.open("rb") as f:
                archive.addfile(header, f)
with tarfile.open(dest, "r:gz") as archive:
    for item in archive:
        name = item.name.removeprefix("submissions/final/")
        if hashlib.sha256(archive.extractfile(item).read()).hexdigest() != digests.pop(name):
            raise SystemExit(f"Archive mismatch in {name}")
if digests:
    raise SystemExit("Incomplete archive")
print(hashlib.sha256(dest.read_bytes()).hexdigest(), dest)
