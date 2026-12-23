# Broadcast domination in Lean 4

[中文说明](README.zh-CN.md) · [Verification](VERIFY.en.md) · [Audit](AUDIT.en.md) · [Theorem map 中文](THEOREMS.md) · [Release notes](RELEASE.md)

This independent supplement accompanies the 55-page [v2.0.0 research preprint](https://raw.githubusercontent.com/fly-ctrl/broadcast-domination/a280e2711d772384579a3c5173f4306f740f7dcb/full/broadcast-domination-full.pdf) *Broadcast Domination on the Square Grid and in the Plane. Exact densities, constant signal and optimal lattices*. The article has not been peer reviewed. Its numbering and definitions are the point of reference for the formal statements.

The project contains Lean 4 proofs of the formal counterparts of Theorems A–I, finite certificates and the scripts used to inspect their dependencies. Start with [the main statements](Broadcast/Results.lean), [Theorem C](Broadcast/ResultC.lean) and [the printed types](evidence/statements.txt). The [direct definitions](Broadcast/Original.lean) use sets of towers, sums of received signals and window counts. Their `Text` results share the underlying proofs with the `Paper` results.

| Check | Recorded outcome |
|---|---|
| Build from source in an isolated project directory | 551 of 551 project modules |
| Additional module replay in separate processes | 473 earlier + 78 supplemental = **551 of 551** |
| Traced endpoints with complete project-module replay | 41 of 41 |
| Printed axiom reports | 5,392 named statements, union of `propext`, `Classical.choice` and `Quot.sound` |
| New work in this supplement | Only the previously missing square blocks 001–048 and 050–079 |

For example, a 53-tower witness gives the upper bound on a $16\times16$ board. Minimality needs the lower bound as well. All 80 blocks in that argument now have an extra replay, including the two checked in the earlier batch. See [the dependency table](evidence/claim-coverage.csv) and [individual process records](evidence/replay-records.csv).

## How to check

Use Python 3.9+ in this directory. These two commands inspect the files and the import graph offline.

```sh
python3 -B check_evidence.py
python3 -B verify.py plan
```

To check the proofs yourself, prepare Lean 4.33.1 and the locked dependencies as described in [VERIFY.en.md](VERIFY.en.md). Start with a clean project build directory. Allow several hours for large certificates.

```sh
python3 -B verify.py build
python3 -B verify.py audit
python3 -B verify.py replay
python3 -B check_evidence.py --replay-dir .verification
```

The last command compares the new markers to the inventory. The Lean commands perform the actual mathematical checks. The archive contains no compiled objects or upstream dependencies. The [verification guide](VERIFY.en.md) also gives a quick witness check and a way to repeat just the 78 targeted replays.

## Scope

The count 551 includes the root import module. Each replay starts from the module's imports and uses the same Lean kernel implementation. It covers the new logical declarations of that module. Upstream packages remain trusted inputs. [Audit details](AUDIT.en.md) describe the treatment of partial execution helpers, the exact scope of each result and the limitations of the evidence.

Some arguments differ from those in the article. Comparing the actual types to the English claims remains essential. See the [certificate guide](CERTIFICATES.md), [review notes](REVIEW.md), [measured costs](COST.md) and [attribution](RELEASE.md). The formal proofs do not establish priority, peer review or the correctness of every argument or program in the preprint.

## Fixed paper version

| Item | Identifier |
|---|---|
| [Paper commit](https://github.com/fly-ctrl/broadcast-domination/tree/a280e2711d772384579a3c5173f4306f740f7dcb/full) | `a280e2711d772384579a3c5173f4306f740f7dcb` |
| PDF SHA-256 | `4080b10a372a93ff35ee0a15649bfa7ec620358a0b6427f53ba0dae89630ef3a` |
| TeX SHA-256 | `b87a3eec6ca94839cd4d0697c567708cdbd3133e681c6973a450fd6df13a4940` |
| [v2.0.0 paper bundle](https://github.com/fly-ctrl/broadcast-domination/releases/tag/v2.0.0) SHA-256 | `06d55ebb8da55c79a982d6176c53e0d41f4b8174ede9b80dab7989a49ba56e8a` |

These identifiers describe the paper. The separate Lean archive has its own checksum file and [internal manifest](SHA256SUMS).
