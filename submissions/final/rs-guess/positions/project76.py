"""Calibrate joined runs using full AVX2 logs and archived AVX-512 results."""
import ast
import json
import re
import sys
import zipfile
from pathlib import Path


def historical(log):
    result = {}
    for mode in ("timed", "secure"):
        pairs = re.findall(rf"^{mode} (\d+) ready=\S+ step=([\d.]+)s", log, re.M)
        if [int(i) for i, _ in pairs] != list(range(1, 17)):
            raise ValueError(f"incomplete historical {mode} log")
        result[mode] = [float(t) for _, t in pairs]
    return result


def joined(log):
    times, sizes = {}, {}
    for line in log.splitlines():
        m = re.fullmatch(r"(?:(timed|secure) )?(?:(control26|public14|public15) )?(\{.*\})(?: proof (\d+))?", line)
        if not m:
            continue
        mode, driver, row, size = m.groups()
        row = ast.literal_eval(row)
        key = (mode or 'timed', driver or row["step"])
        if key in times:
            raise ValueError(f"duplicate {key}")
        times[key] = row["seconds"]
        if driver and sizes.setdefault(driver, int(size)) != int(size):
            raise ValueError("size changed between modes")
    if "signatures=35" not in log or "replays=35" not in log:
        raise ValueError("expected completed joined run")
    return times, sizes


def project(old, times, sizes, archive):
    with zipfile.ZipFile(archive) as f:
        record = json.loads(f.read(".yukon/results/final/evaluation.json"))
    if record["verdict"] != "ACCEPT" or record["provisional"] or not record["comparable"]:
        raise ValueError("requires an accepted, comparable reference")
    steps = record["stream"]["steps"]
    if [x["index"] for x in steps] != list(range(1, 17)):
        raise ValueError("incomplete reference")
    result = dict(commit=record["solution"]["commit"], score=record["score"]["S"])
    for mode in ("timed", "secure"):
        official = [x["P_timed_s"] if mode == "timed" else x["secure"]["seconds"] for x in steps]
        local = [times[mode, i] for i in range(1, 16)]
        prefix = sum(official[:-1])/sum(old[mode][:-1])
        paired = [x/y for x, y in zip(official[:-1], old[mode][:-1])]
        final = official[-1]/old[mode][-1]
        rows = {}
        for name in ("control26", "public14", "public15"):
            end = times[mode, name]
            projected = sum(local)*prefix + end*final
            # A second scenario normalizes to the current private control.
            # It assumes common prefix cost and a proportional terminal change.
            relative = sum(official[:-1]) + official[-1]*end/times[mode, "control26"]
            rows[name] = dict(bytes=sizes[name], local_final=end, local_total=sum(local)+end,
                              estimated_final=end*final, estimated_total=projected,
                              relative_total=relative)
            if mode == "timed":
                rows[name].update(estimated_score=projected*sizes[name],
                                  relative_score=relative*sizes[name])
        result[mode] = dict(prefix_factor=prefix, final_factor=final,
                            first=paired[0]*local[0], max_prefix=max(x*y for x,y in zip(paired,local)),
                            local_prefix=sum(local), local_max_prefix=max(local), rows=rows)
    return result


if __name__ == "__main__":
    historical_log, joined_log, *archives = map(Path, sys.argv[1:])
    old = historical(historical_log.read_text())
    times, sizes = joined(joined_log.read_text())
    print(json.dumps([project(old, times, sizes, a) for a in archives], indent=2))
