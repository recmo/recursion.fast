"""Match an official final-track diagnostic ZIP to a local release archive.

Checks source identity and reports the verdict separately from certification.
This does not authenticate the origin of the ZIP or rerun the evaluator.
"""
import argparse
import hashlib
import json
from pathlib import Path
import tarfile
import zipfile

from audit_package import digest


def git_id(kind, data):
    header = f"{kind} {len(data)}\0".encode()
    return hashlib.sha1(header + data).digest()


def source_tree(archive):
    dirs = {"": {}, "lean": {}, "prover": {}}
    hashes = {}
    total = 0
    prefix = "submissions/final/"
    with tarfile.open(archive, "r|gz") as tar:
        for member in tar:
            name = member.name
            if member.isdir() and name in {prefix[:-1], prefix+"lean", prefix+"prover"}:
                continue
            folder, _, base = name.removeprefix(prefix).rpartition("/")
            if (not member.isfile() or name in hashes or member.mode & 0o111
                    or not name.startswith(prefix) or folder not in dirs
                    or name != prefix + (folder + "/" if folder else "") + base
                    or not base or base in (".", "..") or (not folder and base != "claim.json")):
                raise ValueError(f"unexpected archive entry {name}")
            data = tar.extractfile(member).read()
            hashes[name] = hashlib.sha256(data).hexdigest()
            dirs[folder][base] = b"100644 " + base.encode() + b"\0" + git_id("blob", data)
            total += len(data)
            if not folder:
                claim = json.loads(data)
    if not all(dirs.values()):
        raise ValueError("missing claim, Lean or assembly")
    for folder in ("lean", "prover"):
        tree = git_id("tree", b"".join(v for _, v in sorted(dirs[folder].items())))
        dirs[""][folder] = b"40000 " + folder.encode() + b"\0" + tree
    root = git_id("tree", b"".join(v for _, v in sorted(dirs[""].items()))).hex()
    return root, hashes, total, claim


def audit(candidate, diagnostics, commit):
    archive = candidate / "unified.tar.gz"
    tree, hashes, total, claim = source_tree(archive)
    manifest = "".join(f"{h}  {n}\n" for n,h in sorted(hashes.items()))
    if manifest != (candidate / "SHA256SUMS").read_text():
        raise ValueError("archive manifest mismatch")
    with zipfile.ZipFile(diagnostics) as z:
        prefix = ".yukon/results/final/evaluation.json"
        run = json.loads(z.read(prefix))
        cert = json.loads(z.read(prefix + ".cert.json"))
    solution = dict(repository="Layr-Labs/recursion.fast", commit=commit,
                    path="submissions/final", tree=tree)
    if run["solution"] != solution or cert["solution"] != solution:
        raise ValueError("official commit or submission tree differs")
    sizes = cert["entry_size"]
    if (len(hashes), total) != (sizes["files"], sizes["bytes"]):
        raise ValueError("official entry size differs")
    sources = {Path(n).name: h for n,h in hashes.items() if "/prover/" in n}
    if sources != run["prover"]["sources"]:
        raise ValueError("official assembly differs")
    for record in (cert, run["certificate"]):
        if record["claim"] != claim or record["badge_sha256"] != run["harness"]["badge_sha256"]:
            raise ValueError("official claim or badge differs")
        if record["status"] != "ok" or record["reasons"] or record["provisional_reasons"]:
            raise ValueError("official certificate did not pass")
    return dict(commit=commit, tree=tree, archive=digest(archive), files=len(hashes),
                bytes=total, certificate=cert["status"], verdict=run["verdict"],
                reject_stage=run.get("reject_stage"), prover=run["prover"]["binary_sha256"],
                badge=cert["badge_sha256"]["verify"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("diagnostics", type=Path)
    parser.add_argument("commit", help="full validation PR head SHA")
    print(json.dumps(audit(**vars(parser.parse_args()))))
