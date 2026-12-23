#!/usr/bin/env python3
"""Check the local receipt and its relationship to the sources, without invoking Lean.

Run from the root of the Lean supplement. Requires Python 3.9+.
To check proofs, use verify.py. This tool only cross-checks recorded observations.
"""
import argparse
from collections import Counter
import csv
import datetime as dt
from decimal import Decimal
import hashlib
import io
import json
import re
from pathlib import Path
import sys
import zipfile

EVIDENCE = Path("evidence")
BASE_ZIP = "d2bb51c09bb7637123abf1cc97ced044ad28cb3e096c6299dbbf3b708baa1fb0"
BASE_REPORTS = "cd3b37e2156b23dca5f6e8d66b03db819a6dd9381e9868e825fa3e692a5fd029"
PROFILE = "44521d7c32f79dafda1271f5eb33c66a9affc51a696f2a2da76c89fc1bea1aa7"
BASE_INPUTS = "a7fa14443449cfca8c18cd6a713ed2c5dacf9e626607d584083a7ba7230e3244"
LATER = {"Broadcast.SquareBlock%03d" % k for k in range(80) if k not in (0, 49)}
THREE = {"Broadcast.Paper.C", "Broadcast.Text.C", "Broadcast.Board.square_minimum"}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    return digest(Path(path).read_bytes())


def hash_map(mapping):
    text = json.dumps(mapping, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return digest(text.encode("utf-8"))


def records(path):
    with (EVIDENCE / path).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream))


def encoded(rows):
    out = io.StringIO(newline="")
    writer = csv.DictWriter(out, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return out.getvalue().encode()


def by_key(rows, key):
    mapping = {row[key]: row for row in rows}
    require(len(mapping) == len(rows), "duplicate key in " + key)
    return mapping


def read_lines(path):
    return Path(path).read_text(encoding="utf-8").splitlines()


def marker(module):
    return "REPLAY OK " + module


def files_and_versions():
    paths = {}
    for line in read_lines("SHA256SUMS"):
        expected, name = line.split("  ", 1)
        path = Path(name)
        require(name not in paths and not path.is_absolute() and ".." not in path.parts
                and path.as_posix() == name, "invalid manifest entry " + name)
        require(path.is_file() and not path.is_symlink(), "missing or linked file " + name)
        require(all(not p.is_symlink() for p in path.parents), "linked parent " + name)
        require(file_hash(path) == expected, "SHA256 mismatch for " + name)
        paths[name] = expected
    required = {"AUDIT.md", "AUDIT.en.md", "README.md", "README.zh-CN.md", "COST.md",
                "VERIFY.md", "VERIFY.en.md", "RELEASE.md", "REVIEW.md", "THEOREMS.md",
                "CERTIFICATES.md", "check_evidence.py"}
    required.update("evidence/" + n for n in (
        "modules.csv", "inventory.txt", "claims.csv", "replay.txt", "jobs.csv", "controls.txt",
        "statements.txt", "pins.json", "quick.txt", "axioms.txt", "warnings.txt", "verification.txt",
        "replay-records.csv", "identity.json", "supplement.jsonl", "claim-coverage.csv", "checks.csv"))
    inputs = {n: h for n, h in paths.items() if n.endswith(".lean") or n.startswith("scripts/")
              or n in {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.py"}}
    require(len(inputs) == 562 and hash_map(inputs) == BASE_INPUTS, "project inputs changed")
    require(set(paths) == required | set(inputs), "unexpected report set")
    data = json.loads((EVIDENCE / "identity.json").read_text(encoding="utf-8"))
    profile = data["before"]
    require(profile == data["after"] and hash_map(profile) == data["profile_sha256"] == PROFILE,
            "before/after profile mismatch")
    require(profile["origin_zip_sha256"] == BASE_ZIP and profile["project_inputs_sha256"] == BASE_INPUTS,
            "wrong baseline")
    require(profile["driver_sha256"] == inputs["scripts/Replay.lean"], "wrong replay driver")
    packages = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    require(len(packages) == 9 and {p["name"]: p["rev"] for p in packages} == profile["pins"],
            "incorrect package revisions")
    prior = data["original_evidence_sha256"]
    require(hash_map(prior) == BASE_REPORTS, "wrong original report hashes")
    require(data["preserved_original_log_files"] == 478, "baseline log inventory")
    for entry in prior.keys() - {"modules.csv", "replay.txt", "verification.txt", "jobs.csv"}:
        require(paths["evidence/" + entry] == prior[entry], "changed inherited report " + entry)
    print("MANIFEST OK", len(paths), "files, 562 original project inputs")
    return inputs, prior, profile


def check_optional_original(archive, inputs, prior):
    require(file_hash(archive) == BASE_ZIP, "baseline archive digest")
    with zipfile.ZipFile(archive) as z:
        require(len(z.infolist()) == 583 and z.testzip() is None, "baseline archive CRC or count")
        prefix = "broadcast-domination-lean4/"
        for name, expected in inputs.items():
            require(digest(z.read(prefix + name)) == expected, "different original file " + name)
        for name, expected in prior.items():
            require(digest(z.read(prefix + "evidence/" + name)) == expected, "original report " + name)
    print("BASELINE ZIP OK")


def check_modules(order, prior, compiled):
    rows = records("modules.csv")
    require([r["module"] for r in rows] == order, "import order mismatch")
    modules = by_key(rows, "module")
    require(len(order) == 551 and LATER <= modules.keys(), "module set")
    previous = []
    for m, r in modules.items():
        rel = Path(m.replace(".", "/") + ".lean")
        require(r["source"] == rel.as_posix() and r["source_sha256"] == file_hash(rel), "source " + m)
        require(r["extra_replay"] == "yes", "unreplayed " + m)
        if compiled:
            require(file_hash(compiled / rel.with_suffix(".olean")) == r["local_olean_sha256"],
                    "local compiled file " + m)
        previous.append(dict(r, extra_replay="no" if m in LATER else "yes"))
    require(digest(encoded(previous)) == prior["modules.csv"], "baseline module inventory")
    if compiled:
        print("ORIGINAL PROJECT OBJECTS MATCH", len(order))
    marks = read_lines(EVIDENCE / "replay.txt")
    require(marks == [marker(m) for m in order], "marker order or completeness")
    old_marks = "".join(marker(m) + "\n" for m in order if m not in LATER)
    require(digest(old_marks.encode()) == prior["replay.txt"], "baseline markers")
    return modules


def check_receipts(modules, prior, profile, replay_dir):
    jobs = records("jobs.csv")
    new_jobs = [r for r in jobs if r["phase"] in {"supplement", "checks"}]
    require(jobs[-len(new_jobs):] == new_jobs, "supplemental ledger order")
    original = jobs[:-len(new_jobs)]
    require(digest(encoded(original)) == prior["jobs.csv"], "baseline resource ledger")
    require((EVIDENCE / "jobs.csv").read_bytes().startswith(encoded(original)), "changed ledger prefix")
    old = [r for r in original if r["phase"] == "replay" and r["module_if_applicable"]]
    added = [r for r in new_jobs if r["phase"] == "supplement"]
    require(len(old) == 473 and len(added) == 78, "replay batch sizes")
    times = by_key(old + added, "module_if_applicable")
    attempts = by_key([json.loads(l) for l in read_lines(EVIDENCE / "supplement.jsonl")], "module")
    require(set(attempts) == LATER, "78 new modules differ from requested set")
    receipt = by_key(records("replay-records.csv"), "module")
    require(set(receipt) == set(modules), "incomplete replay records")
    inventory = read_lines(EVIDENCE / "inventory.txt")
    counts = {m: (c, t) for m, c, t in re.findall(
        r"^MODULE (\S+) constants=(\d+) theoremEntries=(\d+)$", "\n".join(inventory), re.M)}
    partial = Counter(l.split()[1] for l in inventory if l.startswith("PARTIAL "))
    require(set(counts) == set(modules), "different declaration inventory")
    require({m for m, (c, t) in counts.items() if c == "0"} == {"Broadcast", "Broadcast.Base"},
            "empty module set")
    require(sum(int(c) for c, t in counts.values()) == 113491
            and sum(int(t) for c, t in counts.values()) == 103446
            and sum(partial.values()) == 69, "declaration totals")
    require(sum(int(counts[m][0]) for m in LATER) == 84796 and not LATER.intersection(partial)
            and all(counts[m][0] == counts[m][1] for m in LATER), "supplement theorem table")
    for m, src in modules.items():
        r = receipt[m]
        require((r["entries"], r["theorem_entries"]) == counts[m] and
                r["partial_entries"] == str(partial[m]), "inventory " + m)
        name = m.split(".")[-1]
        t = times[name]
        batch = "supplement" if m in LATER else "baseline"
        require(r["batch"] == batch and t["phase"] == ("supplement" if m in LATER else "replay"),
                "batch " + m)
        require(r["exit"] == t["exit"] == "0" and r["marker"] == marker(m), "success " + m)
        require(r["marker_sha256"] == digest((marker(m) + "\n").encode()), "marker hash " + m)
        require(r["driver_sha256"] == profile["driver_sha256"], "driver " + m)
        for key in ("source_sha256", "local_olean_sha256"):
            require(r[key] == src[key], key + " " + m)
        for key in ("start_utc", "cpu_s", "elapsed_s", "maxrss_bytes"):
            require(r[key] == t[key], "resource record " + key + " " + m)
        if m in LATER:
            a = attempts[m]
            require(a["cpu_limit_s"] == 300 and a["elapsed_limit_s"] == 600, "limits " + m)
            require(a["profile_sha256"] == hash_map(profile), "profile " + m)
            require(a["classification"] == "ok" and a["exit"] == 0, "status " + m)
            require(a["success_marker"] == marker(m) and a["log_sha256"] == r["marker_sha256"],
                    "process output " + m)
            require(a["attempt"] == name + "-01" and a["olean_sha256"] == r["local_olean_sha256"],
                    "attempt " + m)
            for key in ("start_utc", "cpu_s", "elapsed_s", "maxrss_bytes", "driver_sha256", "source_sha256"):
                require(str(a[key]) == r[key], "attempt field " + key + " " + m)
            require(dt.datetime.fromisoformat(a["end_utc"]) > dt.datetime.fromisoformat(a["start_utc"]),
                    "elapsed UTC " + m)
            require(0 < a["cpu_s"] <= 301 and 0 < a["elapsed_s"] <= 601 and a["maxrss_bytes"] > 0
                    and a["user_s"] >= 0 and a["system_s"] >= 0,
                    "invalid resource record " + m)
            require(abs(a["cpu_s"] - a["user_s"] - a["system_s"]) < 0.000002, "CPU fields " + m)
        if replay_dir:
            user_log = replay_dir / ("replay-" + m + ".log")
            require(read_lines(user_log).count(marker(m)) == 1, "user replay log " + m)
    admin = records("checks.csv")
    index = [r for r in new_jobs if r["phase"] == "checks"]
    require(len(index) == len(admin) > 0, "administrative ledger")
    stages = by_key(admin, "stage")
    require({"preflight", "prepare", "postflight"} <= set(stages), "missing pre/post checks")
    require(stages["preflight"]["end_utc"] <= min(r["start_utc"] for r in attempts.values())
            and max(r["end_utc"] for r in attempts.values()) <= stages["postflight"]["start_utc"],
            "replays outside pre/post checks")
    for t, a in zip(index, admin):
        require(a["exit"] == "0" and all(a[key] == t[key] for key in
                ("start_utc", "cpu_s", "elapsed_s", "maxrss_bytes", "exit")), "check ledger disagreement")
    cpu = sum(Decimal(t["cpu_s"]) for t in new_jobs)
    require(0 < cpu <= 12000, "supplementary budget")
    replay_cpu = sum(Decimal(t["cpu_s"]) for t in added)
    report = read_lines(EVIDENCE / "verification.txt")
    for line in ("BASELINE REPLAY 473", "ADDITIONAL REPLAY 78/78",
                 "ADDITIONAL EXIT ZERO WITH EXACT MARKER 78/78", "ADDITIONAL FAILURES 0",
                 "OVERLAP 0", "DISTINCT PROJECT MODULES REPLAYED 551/551", "MISSING 0",
                 "ENDPOINTS FULL PROJECT-DEPENDENCY COVERAGE 41/41",
                 "PROFILE BEFORE AND AFTER " + PROFILE,
                 "REPLAY CPU SECONDS (SUPPLEMENT) " + str(replay_cpu)):
        require(report.count(line) == 1, "report summary " + line)
    print("RECEIPTS OK 473 + 78 = 551 distinct modules, all exits 0, all markers present")
    print("SUPPLEMENT CPU THROUGH REPORT CUTOFF", cpu)
    if replay_dir:
        print("USER REPLAY MARKERS OK 551")


def check_claims(order):
    inventory = read_lines(EVIDENCE / "inventory.txt")
    deps = {l.split()[1]: set(l.split()[2:]) for l in inventory if l.startswith("USES ")}
    matrix = records("claims.csv")
    claims = by_key(records("claim-coverage.csv"), "claim")
    require(len(deps) == len(matrix) == len(claims) == 41, "endpoint count")
    require(set(deps) == set(claims) == set(by_key(matrix, "claim")), "endpoint names")
    require(len(set().union(*deps.values())) == 515, "union of project dependencies")
    for row in matrix:
        claim = row.pop("claim")
        require(list(row) == order and set(row.values()) <= {"0", "1"}, "claim matrix columns")
        used = {n for n, v in row.items() if v == "1"}
        require(used == deps[claim] and used, "dependency " + claim)
        n = len(used)
        extra = len(used & LATER)
        require(extra == (78 if claim in THREE else 0), "baseline reachability " + claim)
        require(claims[claim] == dict(claim=claim, reachable=str(n), baseline=str(n-extra),
                supplement=str(extra), replayed=str(n), missing="0"), "coverage " + claim)
    require(len(deps["Broadcast.Paper.C"]) == 170 and len(deps["Broadcast.Text.C"]) == 183
            and len(deps["Broadcast.Board.square_minimum"]) == 112,
            "square proof graph")
    print("CLAIM COVERAGE OK 41 endpoints, Paper.C 170/170, Text.C 183/183, Board.square_minimum 112/112")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--baseline", type=Path, help="optional original local ZIP for a direct comparison")
    ap.add_argument("--compiled", type=Path, help="optional lib/lean directory of the ORIGINAL isolated build")
    ap.add_argument("--replay-dir", type=Path, help="optional directory of your own full verify.py replay logs")
    args = ap.parse_args()
    require(Path.cwd() == Path(__file__).resolve().parent, "run in the project root")
    inputs, prior, profile = files_and_versions()
    if args.baseline:
        check_optional_original(args.baseline, inputs, prior)
    import verify
    order = verify.graph()[0]
    modules = check_modules(order, prior, args.compiled)
    check_receipts(modules, prior, profile, args.replay_dir)
    verify.check_log(EVIDENCE / "inventory.txt")
    check_claims(order)
    print("EVIDENCE OK. Use verify.py for Lean proof checking.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, zipfile.BadZipFile) as exc:
        sys.exit("EVIDENCE REJECTED: " + str(exc))
