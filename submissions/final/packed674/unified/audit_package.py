"""Match a release archive to the source tree and binaries of a clean rf-cert run."""
import argparse
import hashlib
import json
from pathlib import Path
import tarfile


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def audit(candidate, run, replay_binary=None):
    cert = json.loads((run / "certificate.json").read_text())
    prover = json.loads((run / "prover.json").read_text())
    if cert["status"] != "ok" or cert["reasons"] or cert["provisional_reasons"]:
        raise ValueError("certificate did not pass")
    prefix = "submissions/final/"
    lean = run / "work/tree/submission"
    expected = {prefix + "lean/" + p.name: digest(p) for p in lean.glob("*.lean")}
    expected.update({prefix + "prover/" + name: h for name, h in prover["sources"].items()})
    claim = prefix + "claim.json"
    archive = candidate / "unified.tar.gz"
    seen = {}
    total = 0
    with tarfile.open(archive, "r|gz") as tar:
        for member in tar:
            name = member.name
            if member.isdir() and name in {prefix.rstrip("/"), prefix+"lean", prefix+"prover"}:
                continue
            if not member.isfile() or name in seen or name not in expected and name != claim:
                raise ValueError(f"unexpected archive entry {name}")
            total += member.size
            with tar.extractfile(member) as f:
                if name == claim:
                    data = f.read()
                    if json.loads(data) != cert["claim"]:
                        raise ValueError("declaration mismatch")
                    expected[name] = hashlib.sha256(data).hexdigest()
                    seen[name] = expected[name]
                else:
                    seen[name] = hashlib.file_digest(f, "sha256").hexdigest()
    if seen != expected or claim not in seen:
        raise ValueError("archived Lean or assembly differs from the clean run")
    if len(seen) != cert["entry_size"]["files"] or total != cert["entry_size"]["bytes"]:
        raise ValueError("entry size mismatch")
    manifest = "".join(f"{h}  {name}\n" for name,h in sorted(seen.items()))
    if (candidate / "SHA256SUMS").read_text() != manifest:
        raise ValueError("archive manifest mismatch")
    badge = digest(run / "work/badge/verify")
    binary = digest(run / "bin/prover")
    if badge != cert["badge_sha256"]["verify"] or binary != prover["binary_sha256"]:
        raise ValueError("binary digest mismatch")
    if replay_binary is not None and digest(replay_binary) != binary:
        raise ValueError("replay executable differs from rf-cert link")
    return dict(archive=digest(archive), files=len(seen), bytes=total, prover=binary, badge=badge)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("run", type=Path)
    parser.add_argument("--replay-binary", type=Path)
    print(json.dumps(audit(**vars(parser.parse_args()))))
