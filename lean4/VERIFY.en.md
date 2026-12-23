# Verify the Lean supplement

[中文复验说明](VERIFY.md) · [Audit](AUDIT.en.md) · [Costs](COST.md)

Use a UTF-8 POSIX terminal and Python 3.9 or later. Work in an empty directory for the archive extraction. For the mathematical checks use Git, Lean 4.33.1 and its Lake. The project does not include the toolchain, upstream packages or compiled objects. It does include the explicit certificates. No original paper program or external solver is needed.

## 1. Inspect the files offline

Compare the archive digest against a value obtained from a trusted source. With the companion checksum in the same directory, use the commands below. On systems with `sha256sum`, replace `shasum -a 256` by `sha256sum`. If using a repository checkout, start at the `cd lean4` step.

```sh
shasum -a 256 -c broadcast-domination-lean-v1.0.0.zip.sha256
unzip broadcast-domination-lean-v1.0.0.zip
cd lean4
shasum -a 256 -c SHA256SUMS
python3 -B check_evidence.py
python3 -B verify.py plan
```

Expect `EVIDENCE OK` and a plan for 551 modules. [check_evidence.py](check_evidence.py) checks the recorded data and the 562 fixed inputs without calling Lean. It reconstructs the earlier 473 markers, earlier module table and original resource ledger prefix and compares the digests. It checks that all 78 new records are distinct, have the expected status and agree with the combined records. It also compares the matrix, all 41 dependency sets and their coverage.

The optional `--baseline` argument takes the earlier local Lean ZIP. The optional `--compiled` argument takes the original isolated build's `.lake/build/lib/lean` directory for comparison with its own hashes. Neither is required for a fresh verification. Object bytes can vary across machines. Compare sources, types and successful checks.

## 2. A quick example using just Lean

Clear inherited project search paths. Use the pinned distribution selected by `lean-toolchain` or place that distribution's `bin` directory first in `PATH`.

```sh
unset LEAN_PATH LEAN_SRC_PATH
lean --version
lake --version
mkdir -p .verification/quick/Broadcast
lean -o .verification/quick/Broadcast/Square.olean Broadcast/Square.lean
LEAN_PATH=.verification/quick lean scripts/Quick.lean
LEAN_PATH=.verification/quick lean scripts/Mutation.lean
```

The [witness check](scripts/Quick.lean) concerns 53 towers on a $16\times16$ square. For received signals 3, 4, 5 and 6 the counts are 141, 95, 16 and 4, giving a total signal of 907. The [mutation checks](scripts/Mutation.lean) prove two altered inputs invalid. This quick example gives the upper bound and a counterexample to an older formula. The exact minimum also requires `Broadcast.Board.square_minimum`.

## 3. Prepare dependencies

Keep [lake-manifest.json](lake-manifest.json) and [lean-toolchain](lean-toolchain) unchanged. All nine revisions, including Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, are listed in [pins.json](evidence/pins.json). If you have the corresponding local packages and compiled dependencies, skip the download. Otherwise the following uses the Mathlib cache utility and may need network access.

```sh
export MATHLIB_NO_CACHE_ON_UPDATE=1
python3 -B verify.py cache-inputs
lake exe cache get $(python3 -B verify.py cache-inputs)
```

For stronger independence, prepare the upstream libraries yourself from the pinned revisions. Ensure no other project supplies `Broadcast` modules on the search path. Avoid updating the lockfile during preparation.

## 4. Build the project and inspect axioms and types

Start with no local project build artifacts in `.lake/build`. Keep any prepared upstream packages separate.

```sh
python3 -B verify.py build
python3 -B verify.py audit
```

* `build` uses a staged order, isolates large certificates, sets two Lean threads and ends with the default Lake build. Look for `BUILD OK`. Check `.verification/build-Broadcast.*.log` during long computations. To resume an interrupted build, repeat the same command. Lake reuses completed steps. `--from-module` requires a target from `plan`.
* `audit` runs [Audit.lean](Audit.lean), [Inventory.lean](scripts/Inventory.lean) and [Statements.lean](Statements.lean). Expect `AUDIT OK`. Review the files in `.verification/` and compare them with [axioms](evidence/axioms.txt), [inventory](evidence/inventory.txt) and [statements](evidence/statements.txt). Compare the mathematical types with the preprint, especially the domains of equality and periodicity claims and the treatment of ties.
* To work on a smaller part, use `python3 -B verify.py build --only Exact33` or `python3 -B verify.py build --only ResultC`. This builds a dependency closure. It does not establish full-library acceptance.

## 5. Additional replay

After building the project, run the full replay in a fresh log directory or a clean working copy. This can take hours. Each module is checked in a separate Lean process. The driver sets one Lean thread.

```sh
python3 -B verify.py replay
python3 -B check_evidence.py --replay-dir .verification
```

Expect `REPLAY OK 551` and a successful exit from the first command. The second checks that each of the 551 logs contains the right success line. It cannot reconstruct process exits from user logs. Retain the original exit status. `python3 -B verify.py all` runs the build, audit and full replay in order. To resume, use `--from-module` with a fully qualified module and reconcile the earlier logs. A resumed invocation reports only its own suffix.

For a single already compiled target, use the command below. The driver's `replayFromImports` loads the imports and replays the new declarations in the selected module. The `--only` option on `verify.py replay` includes transitive dependencies and therefore has different scope.

```sh
BROADCAST_MODULE=Broadcast.SquareBlock001 lake env lean scripts/Replay.lean
```

### Reproduce just the supplemental batch

This optional recipe is for readers with a verified full build who want to run only the targeted 78. It runs them serially, one fresh process per module, without building or separately replaying their imports. The sample refuses to overwrite an earlier output directory. Start it from the project root with matching compiled objects and imports. It does not cover the other 473.

```sh
unset LEAN_PATH LEAN_SRC_PATH
LEAN_NUM_THREADS=1 lake env python3 -B - <<'PY'
import os
from pathlib import Path
import subprocess

out = Path(".verification/supplement")
out.mkdir(parents=True, exist_ok=False)
for k in [*range(1, 49), *range(50, 80)]:
    module = f"Broadcast.SquareBlock{k:03d}"
    env = dict(os.environ, BROADCAST_MODULE=module, LEAN_NUM_THREADS="1")
    proc = subprocess.run(["lean", "scripts/Replay.lean"], env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out / (module + ".log")).write_bytes(proc.stdout)
    (out / (module + ".exit")).write_text(str(proc.returncode) + "\n")
    if proc.returncode or proc.stdout.splitlines() != [("REPLAY OK " + module).encode()]:
        raise SystemExit("Check failed for " + module)
    print(module, "OK", flush=True)
print("Supplement complete, 78 of 78")
PY
```

## How to interpret failures

An unavailable import, changed hash or mismatched lockfile calls for an environment check. An interrupted job, allocation error, heartbeat exhaustion or timeout calls for a resource check. A declaration rejection in the expected environment requires inspecting the named declaration and the complete diagnostic. Treat a missing marker or nonzero exit as an incomplete check. Preserve the failed output. A successful consistency check over reports alone cannot establish that a proof passes Lean.
