# Audit of the Lean 4 supplement

[中文报告](AUDIT.md) · [Verification procedure](VERIFY.en.md) · [Recorded results](evidence/verification.txt) · [Resources](COST.md)

## Decision and scope

**All 551 project modules have a successful source build and an additional replay record.** This is a combined result from two batches on one machine. The first acceptance included an isolated build and 473 extra replays. The second added only the missing 78. The disjoint union is the complete import graph of [Broadcast.lean](Broadcast.lean). All 78 new processes returned 0 with exactly the expected marker. There were no retries, timeouts, environment failures or kernel rejections in that batch.

This result concerns the formal statements in this project, based on the [55-page v2.0.0 preprint](https://raw.githubusercontent.com/fly-ctrl/broadcast-domination/a280e2711d772384579a3c5173f4306f740f7dcb/full/broadcast-domination-full.pdf). The statements, proof terms as recorded in the project objects, verification drivers and package pins were held fixed. The supplement changes the replay evidence. It introduces no new mathematical assumptions.

## Main results

The rows refer to [`Broadcast.Paper`](Broadcast/Results.lean) and [`Broadcast.Paper.C`](Broadcast/ResultC.lean). All nine passed the original isolated source build and axiom checks. The columns count distinct project modules reached by the declaration graph for each statement. Shared modules recur in different rows.

| Result | Scope | Earlier | Added | Replayed / reached |
|---|---|---:|---:|---:|
| A | Grid and plane bounds, long-range values and periodic classification | 64 | 0 | 64/64 |
| B | Demands 3 and 4 on the grid, minimizers and stability | 173 | 0 | 173/173 |
| C | Rectangles and the 16 × 16 minimum | 92 | 78 | 170/170 |
| D | Constant raw signal and the four line families | 31 | 0 | 31/31 |
| E | Optimal single lattices in the plane and equality cases | 37 | 0 | 37/37 |
| F | Diagonal two-coset patterns and comparisons | 47 | 0 | 47/47 |
| G | Optimal single integer lattices and equality cases | 58 | 0 | 58/58 |
| H | Two-coset strict improvements in the specified cases | 72 | 0 | 72/72 |
| I | Optimal standard patterns, ties and exceptions | 88 | 0 | 88/88 |

The [theorem map](THEOREMS.md) gives the exact hypotheses, exceptions, classification statements and links to individual proofs. In particular the unrestricted long-range values in A do not assume periodicity. The grid classification in A has a further demand restriction. E and G optimize within single lattices, I within standard patterns. F and H supply constructions and comparisons. The [printed declarations](evidence/statements.txt) and [direct model](Broadcast/Original.lean) allow a separate check of the mathematical interpretation. The `Text` statements restate values or give witnesses and do not replace the full classification results.

## What changed for the square

The equality $\gamma_{3,3}(G_{16,16})=53$ needs two inequalities. A [53-tower pattern](Broadcast/Square.lean) yields one. The [minimum proof](Broadcast/ExactC.lean) applies the four-corner lower bound to a realizing set of towers. The [joining argument](Broadcast/QuarterJoin.lean), [root check](Broadcast/QuarterChecked.lean), count refinement and settlement use all 80 numbered search blocks. This lower bound is separate from the transfer argument for general rectangles.

| Endpoint under `Broadcast` | Earlier | Added | Replayed / reached |
|---|---:|---:|---:|
| `Paper.C` | 92 | 78 | 170/170 |
| `Text.C` | 105 | 78 | 183/183 |
| `Board.square_minimum` | 34 | 78 | 112/112 |

Only these three of the 41 traced endpoints gained module coverage. The earlier batch included `SquareBlock000` and `SquareBlock049`. The new batch contains exactly `SquareBlock001` through `SquareBlock048` and `SquareBlock050` through `SquareBlock079`. In the original inventory these 78 modules account for 84,796 theorem entries, including generated declarations. This is a table count, with no claim of that many independent mathematical results. The two import-only modules `Broadcast` and `Broadcast.Base` have zero new declarations. They are included in the 551 module count.

## Input identity and scope of the replay

1. The earlier local source archive has SHA-256 `d2bb51c09bb7637123abf1cc97ced044ad28cb3e096c6299dbbf3b708baa1fb0`. Its CRC, manifest and all 582 listed files matched the retained local copies before and after the run. The 562 project inputs, including verification scripts and configuration, also matched the isolated build directory byte for byte. All 551 project sources and all 551 corresponding local `.olean` files matched their earlier per-module hashes. The original 473 replay records were joined to their exit codes, success lines, source and object hashes and resource usage. The 478 earlier log files selected for comparison were unchanged.
2. The toolchain was Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` with Lake `5.0.0-src+819816b`. The nine [locked packages](lake-manifest.json) matched their recorded Git revisions, including Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Their tracked trees were clean. The import roots were checked against the isolated build and the pinned installations. The retained toolchain archive matched 9,953 selected programs, libraries and compiled files.
3. The earlier evidence did not provide individual hashes of upstream package objects. The new comparison covers **before and after this run** for 9,802 upstream `.olean` files and fragments. It gives no retrospective byte-level guarantee for those upstream objects. The [identity report](evidence/identity.json) records the two snapshots and aggregate digests. The combined profile SHA-256 is `44521d7c32f79dafda1271f5eb33c66a9affc51a696f2a2da76c89fc1bea1aa7`.
4. Each target used a fresh Lean process, the original [driver](scripts/Replay.lean) and `LEAN_NUM_THREADS=1`. The first target ran alone, then at most three ran simultaneously. The driver calls `LeanChecker`'s `replayFromImports` on a single named module. The distribution reads its stored data, constructs the import environment and invokes `Environment.replay` on its new constants. Imported modules are loaded again as needed. They were never scheduled for another replay in this batch. There was no Lake build in the additional acceptance.
5. Acceptance required exit 0, an exact one-line `REPLAY OK Broadcast.SquareBlockNNN` output and unchanged source, object and driver digests. The local comparison also checks per-process records and the disjoint partition before producing [the combined table](evidence/replay-records.csv). The [78 new receipts](evidence/supplement.jsonl) include the start and end times, CPU split, elapsed time, maximum RSS, limits, classification and digests. The process ID and local paths are omitted. For both batches the marker digest covers the success line and its LF. The earlier logs also carried a wrapper timing line.

## Axioms and computational evidence

The following checks were obtained on the earlier build. The corresponding original output files have the same hashes in this supplement.

* [Audit.lean](Audit.lean) runs `#print axioms` for the 5,392 listed public theorems and lemmas. The [output](evidence/axioms.txt) has 37 with none, 658 with `propext` alone, 1,546 with `propext` and `Quot.sound`, and 3,151 with all three standard axioms. Each of A–I uses exactly `propext`, `Classical.choice` and `Quot.sound`.
* [Inventory.lean](scripts/Inventory.lean) examined all 113,491 project declaration entries. It found no project axiom and no unsafe project declaration. Of the 103,446 theorem entries, 90,266 have private names. The 69 generated partial execution helpers are listed in [the inventory](evidence/inventory.txt). They are excluded from the logical roots. The raw kernel dependency walk rejects an unsafe or partial dependency. The project uses no `sorry`, `admit` or `native_decide`.
* Lean's `collectAxioms` and a separate walk using `getUsedConstantsAsSet` agreed on the union of the three listed axioms. The latter traversed 170,787 names, reaching into upstream libraries. The separate project provenance walk stops at the upstream boundary. For each of 41 roots it records actually referenced declarations, including type dependencies. In aggregate the roots reach 515 distinct project modules. All 551 received replay checks, including those outside this union. A reachable module need not be indispensable in every detail.
* The [certificates](CERTIFICATES.md) are Lean source data with checked connections to the mathematical claims. Neither external search output nor the Python report checker supplies an axiom. [Earlier negative controls](evidence/controls.txt) and [review notes](REVIEW.md) describe the distinction between mathematical counterexamples to prototypes and checks of the evidence tooling. The [32 recorded warnings](evidence/warnings.txt) concern exponent evaluation in `Review4`. That module passed replay in the earlier batch.

## All traced endpoints

Names omit `Broadcast.`. The original [binary incidence table](evidence/claims.csv) is compared with the `USES` lines and the combined replay set. The [coverage table](evidence/claim-coverage.csv) gives machine-readable counts.

| Endpoint | Reached | Earlier | Added | Replayed | Missing |
|---|---:|---:|---:|---:|---:|
| `Paper.A` | 64 | 64 | 0 | 64 | 0 |
| `Paper.B` | 173 | 173 | 0 | 173 | 0 |
| `Paper.C` | 170 | 92 | 78 | 170 | 0 |
| `Paper.D` | 31 | 31 | 0 | 31 | 0 |
| `Paper.E` | 37 | 37 | 0 | 37 | 0 |
| `Paper.F` | 47 | 47 | 0 | 47 | 0 |
| `Paper.G` | 58 | 58 | 0 | 58 | 0 |
| `Paper.H` | 72 | 72 | 0 | 72 | 0 |
| `Paper.I` | 88 | 88 | 0 | 88 | 0 |
| `Text.A_grid` | 33 | 33 | 0 | 33 | 0 |
| `Text.A_plane` | 32 | 32 | 0 | 32 | 0 |
| `Text.B` | 109 | 109 | 0 | 109 | 0 |
| `Text.C` | 183 | 105 | 78 | 183 | 0 |
| `Text.D` | 36 | 36 | 0 | 36 | 0 |
| `Text.E` | 40 | 40 | 0 | 40 | 0 |
| `Text.F` | 58 | 58 | 0 | 58 | 0 |
| `Text.G` | 65 | 65 | 0 | 65 | 0 |
| `Text.H` | 77 | 77 | 0 | 77 | 0 |
| `Text.I` | 92 | 92 | 0 | 92 | 0 |
| `Grid.exact_A` | 25 | 25 | 0 | 25 | 0 |
| `Plane.exact_A` | 28 | 28 | 0 | 28 | 0 |
| `Grid.exact33` | 18 | 18 | 0 | 18 | 0 |
| `Grid.exact34` | 18 | 18 | 0 | 18 | 0 |
| `Grid.exact43` | 57 | 57 | 0 | 57 | 0 |
| `Grid.exact44` | 44 | 44 | 0 | 44 | 0 |
| `Grid.stability33` | 55 | 55 | 0 | 55 | 0 |
| `Board.square_minimum` | 112 | 34 | 78 | 112 | 0 |
| `Board.lower_C` | 51 | 51 | 0 | 51 | 0 |
| `Board.upper_C` | 16 | 16 | 0 | 16 | 0 |
| `Grid.exact_D` | 27 | 27 | 0 | 27 | 0 |
| `Grid.raw_criterion` | 36 | 36 | 0 | 36 | 0 |
| `Grid.strict_capped` | 39 | 39 | 0 | 39 | 0 |
| `Grid.two_blocks` | 13 | 13 | 0 | 13 | 0 |
| `Grid.Inverse.inverse_strength` | 22 | 22 | 0 | 22 | 0 |
| `Grid.classes_I` | 91 | 91 | 0 | 91 | 0 |
| `Grid.separation_G` | 38 | 38 | 0 | 38 | 0 |
| `Text.grid_strict` | 36 | 36 | 0 | 36 | 0 |
| `Text.plane_strict` | 13 | 13 | 0 | 13 | 0 |
| `Grid.Hermite.confirm` | 29 | 29 | 0 | 29 | 0 |
| `Grid.Hermite.exampleEight` | 31 | 31 | 0 | 31 | 0 |
| `Grid.Hermite.exampleNine` | 31 | 31 | 0 | 31 | 0 |

## Remaining trust and limits

The separate processes use the **same Lean kernel implementation**. This is module replay from imports, with Lean's standard handling of duplicate theorem signatures, generated declarations and excluded unsafe or partial execution helpers. There was no empty-environment replay of the upstream libraries, second kernel implementation, independent machine or formal verification of the toolchain. The installed distribution, loaded imports, operating environment and hardware remain part of the trust boundary.

The reports record local observations. File digests support comparison given a trusted reference. They do not authenticate the author or prove that an execution occurred. Run the [source verification](VERIFY.en.md) to check the mathematics yourself. Human review of the translation from the article to Lean remains essential. A proof by a different argument does not certify every proof step in the paper, the original programs, priority, peer review or a general research capability.
