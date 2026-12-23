#!/usr/bin/env python3
"""Serial Lake build, axiom audit, and LeanChecker replay. Python 3.9+ stdlib.
Run in this directory. This driver is external to the Lean proof library."""
from pathlib import Path
import argparse
import os
import re
import subprocess
import sys

ROOT = "Broadcast"
HEAVY = set("""BalanceData Cull43 Cull44 GateData43 GateData44 Links43
Links44 Nine PairData PriceRim Prune33 Prune44 Rates Review4 RimProof
Sites4 SlopeExamples SmallI Stamp33 Stamp34 Sweep Target43 Target44 TinyLoss
TwistFees QuarterChecked HermiteEight HermiteNine StandardCensus""".split())

def module_file(root, name):
    return root / (name.replace(".", "/") + ".lean")

def graph(root=Path("."), start=ROOT):
    """Read the explicit imports. Return a deterministic dependency order."""
    modules, deps, external, active = [], {}, set(), set()
    def visit(name):
        if name in active:
            raise ValueError(f"cycle through {name}")
        if name in deps:
            return
        active.add(name)
        text = module_file(root, name).read_text(encoding="utf-8")
        direct = []
        for line in text.splitlines():
            if not line.startswith("import "):
                continue
            imp = line.split("--", 1)[0].strip().split()
            if len(imp) != 2:
                raise ValueError(f"unexpected import in {name}")
            child = imp[1]
            if child.startswith("Broadcast."):
                visit(child)
                direct.append(child)
            elif child.startswith("Mathlib."):
                external.add(child)
            else:
                raise ValueError(f"unrecognized dependency {child}")
        active.remove(name)
        deps[name] = direct
        modules.append(name)
    visit(start)
    if start == ROOT:
        present = {"Broadcast." + x.stem for x in (root / ROOT).glob("*.lean")}
        if set(modules) != present | {ROOT}:
            raise ValueError("root import list incomplete: " + repr(present-set(modules)))
    return modules, deps, sorted(external)

def big(name):
    n = name.split(".")[-1]
    return n in HEAVY or n.startswith(("Depth", "SquareBlock", "Batch43_", "Batch44_"))

def targets(modules, deps):
    """Collapse only successive links of a chain. Big jobs are isolated."""
    for i, m in enumerate(modules):
        if not big(m) and i+1 < len(modules):
            nxt = modules[i+1]
            if not big(nxt) and m in deps[nxt] and nxt != ROOT:
                continue
        yield m

def build_args(module):
    # The root also names a library. Use '+' to request its module facet.
    name = "+" + module if module == ROOT else module
    return ["lake", "build", name + ":olean"]

def check_log(path):
    lines = path.read_text(encoding="utf-8").splitlines()
    seen = [x.split()[1] for x in lines if x.startswith("MODULE ")]
    if sorted(seen) != sorted(graph()[0]) or "INVENTORY OK" not in lines:
        raise SystemExit("module inventory incomplete")
    reach = {}
    for line in lines:
        if line.startswith("USES "):
            _, root, *lst = line.split()
            if root in reach or not lst or set(lst)-set(seen):
                raise SystemExit("invalid provenance for " + root)
            reach[root] = {m.split(".")[-1] for m in lst}
    if "PROVENANCE OK" not in lines:
        raise SystemExit("missing provenance")
    for name in ["Paper."+c for c in "ABCDEFGHI"] + ["Text."+c for c in ["A_grid","A_plane",*"BCDEFGHI"]]:
        if "Broadcast."+name not in reach:
            raise SystemExit("missing main claim " + name)
    # Check actual use of the leaf certificates, not just module imports.
    def require(name, required):
        missing = set(required)-reach["Broadcast."+name]
        if missing:
            raise SystemExit("missing dependencies of "+name+": "+repr(sorted(missing)))
    require("Grid.exact33", ["Stamp33"])
    require("Grid.exact34", ["Stamp34"])
    for r, end in [(3,16),(4,3)]:
        require("Grid.exact4"+str(r), [f"Batch4{r}_{i:02d}" for i in range(end)])
    require("Board.lower_C", ["Stamp33"]+[m for m in (s.split(".")[-1] for s in seen) if m.startswith("Depth")])
    require("Board.square_minimum", ["QuarterJoin","QuarterChecked","QuarterRefine","Settlement"]+
            [f"SquareBlock{i:03d}" for i in range(80)])
    for example in ("confirm", "exampleEight", "exampleNine"):
        used = reach["Broadcast.Grid.Hermite."+example]
        if used & {"ExactG","ExactI","SmallI","Projections","Scores","Slope","Winners"}:
            raise SystemExit("reference test used a formula under test")
        require("Grid.Hermite."+example, ["Hermite","HermiteTest","HermiteOpt"])
    print("PROVENANCE", len(reach), "claims, all expected certificate blocks found")
    for line in lines:
        if line.startswith(("TABLES ", "DEPENDENCIES ")):
            print(line)

def run_logged(args, log, env):
    print(*args, flush=True)
    with log.open("w", encoding="utf-8") as f:
        rc = subprocess.run(args, stdout=f, stderr=subprocess.STDOUT, env=env).returncode
    if rc:
        print(log.read_text(encoding="utf-8")[-1800:], file=sys.stderr)
        raise SystemExit(rc)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action", choices=("plan","cache-inputs","build","audit","replay","all"))
    ap.add_argument("--only", help="build/replay the transitive closure of Broadcast.NAME")
    ap.add_argument("--from-module", help="resume replay/build at a listed target, e.g. Broadcast.Stamp34")
    ns = ap.parse_args()
    if ns.only and ns.action not in ("plan", "build", "replay"):
        ap.error("restricted targets are for plan, build or replay")
    if ns.only and not re.fullmatch(r"[A-Za-z0-9_]+", ns.only):
        ap.error("module should be a short name")
    if ns.from_module and ns.action not in ("build","replay"):
        ap.error("--from-module only applies to build or replay")
    order, deps, cache = graph(start=("Broadcast."+ns.only) if ns.only else ROOT)
    stages = list(targets(order,deps))
    if ns.action == "cache-inputs":
        print(" ".join(cache))
        return
    if ns.action == "plan":
        print(f"{len(order)} modules; {len(stages)} serial build steps")
        print("\n".join(stages))
        return
    env = os.environ.copy()
    env.pop("LEAN_PATH",None)
    env.pop("LEAN_SRC_PATH",None)
    env["LEAN_NUM_THREADS"] = "2"
    out = Path(".verification")
    out.mkdir(exist_ok=True)
    if ns.action in ("all","build"):
        if ns.from_module:
            stages = stages[stages.index(ns.from_module):]
        for j,m in enumerate(stages,1):
            print(f"[{j}/{len(stages)}] {m}",flush=True)
            run_logged(build_args(m), out/("build-"+m+".log"), env)
        if not ns.only:
            run_logged(["lake","build"], out/"lake.log", env)
        print("BUILD OK")
    if ns.action in ("all","audit"):
        run_logged(["lake","env","lean","Audit.lean"],out/"axioms.txt",env)
        subprocess.run([sys.executable,"scripts/audit.py",str(out/"axioms.txt")],check=True,env=env)
        run_logged(["lake","env","lean","scripts/Inventory.lean"],out/"inventory.txt",env)
        check_log(out/"inventory.txt")
        run_logged(["lake","env","lean","Statements.lean"],out/"statements.txt",env)
        print("AUDIT OK")
    if ns.action in ("all","replay"):
        if ns.from_module:
            order = order[order.index(ns.from_module):]
        env["LEAN_NUM_THREADS"] = "1"
        for j,m in enumerate(order,1):
            print(f"[{j}/{len(order)}] {m}", flush=True)
            env["BROADCAST_MODULE"]=m
            log=out/("replay-"+m+".log")
            run_logged(["lake","env","lean","scripts/Replay.lean"],log,env)
            if ("REPLAY OK "+m) not in log.read_text(encoding="utf-8").splitlines():
                raise SystemExit(f"missing replay marker for {m}")
        print("REPLAY OK",len(order))

if __name__ == "__main__":
    main()
