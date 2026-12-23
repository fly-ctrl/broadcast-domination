# Lean 4 supplement for the v2.0.0 preprint

Proposed tag `lean-v1.0.0` · Project directory `lean4/` · [Verification](VERIFY.en.md) · [Audit](AUDIT.en.md)

## Suggested release text

This supplement provides Lean 4 proofs of the formal statements corresponding to Theorems A–I in *Broadcast Domination on the Square Grid and in the Plane*. It is tied to the [v2.0.0 preprint](https://github.com/fly-ctrl/broadcast-domination/tree/a280e2711d772384579a3c5173f4306f740f7dcb/full). It includes the mathematical sources, explicit finite certificates, a pinned Lake project, verification scripts, a theorem map and an axiom and dependency audit.

All 551 project modules were built from source and received a separate module replay. The two disjoint batches contain 473 and 78 modules. In particular all 80 square blocks for the $16\times16$ minimum have been replayed. Replay uses the same Lean kernel from each module's imports. Upstream dependencies remain part of the trust boundary.

The paper remains a research preprint without peer review. A formal proof concerns its precise Lean statement. This supplement does not establish priority, validate every argument in the text or replace the earlier paper releases.

## Attribution and scope of use

* `fly-ctrl` is the Project Organizer and Repository Maintainer. The attribution of mathematical contributions to GPT-6.3 Astra Persistent follows the [paper release](https://github.com/fly-ctrl/broadcast-domination/releases/tag/v2.0.0).
* The Lean formalization, proof development and local verification were AI-assisted. Kernel acceptance carries no claim of line-by-line proof authorship or independent human review by the maintainer.
* For the proposed release, keep the existing division of materials by use. The suggested categories are MIT for verification code and proof scripts, CC BY 4.0 for documentation and CC0 1.0 for original mathematical constructions and certificate data. A Lean source file may combine proof code and embedded data. Upstream packages, quotations and third-party material retain their own terms. This local candidate makes no additional license grant. The maintainer should confirm the applicable terms for the final files and grant only rights available to grant.

## Proposed assets

* `broadcast-domination-lean-v1.0.0.zip` contains the single top-level directory `lean4/`. Its [manifest](SHA256SUMS) covers all other files in that directory.
* `broadcast-domination-lean-v1.0.0.zip.sha256` is the detached SHA-256 checksum for that ZIP.

The internal Lake package version remains `0.1.0` to preserve the checked project inputs. The proposed tag versions this evidence bundle independently.

The existing v1.0.0 and v2.0.0 releases keep their original files and identifiers. The Lean tag is a proposal for a separate supplement. No publication date, release URL or supplement commit is asserted here.
