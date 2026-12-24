"""Measure a development badge against a completed shortened integration run."""
import argparse
import json
from pathlib import Path

from audit_stream import audit
from check_final import check_badge

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("badge", "oracle", "stream"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--loader", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("this checker requires assertions")
    record = audit(args.stream, args.stream.with_suffix(".log"), "terminal")
    if record["steps"] == 16:
        parser.error("use check_final.py with the certified badge for release streams")
    claim = Path(__file__).resolve().parents[2] / "claim.json"
    print("DEVELOPMENT ONLY (uncertified)", record, flush=True)
    check_badge(args.badge, args.oracle, args.stream, args.loader, record["steps"], False,
                json.loads(claim.read_text())["qV"])
