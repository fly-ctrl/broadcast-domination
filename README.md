# Broadcast domination on the square grid and in the plane

**[Read the full paper · PDF, 55 pages](https://raw.githubusercontent.com/fly-ctrl/broadcast-domination/a280e2711d772384579a3c5173f4306f740f7dcb/full/broadcast-domination-full.pdf)** · **[Explore the Lean 4 proofs](lean4/)** · [Verification guide](lean4/VERIFY.en.md) · [Axiom and replay audit](lean4/AUDIT.en.md)

A tower of strength $t$ contributes $\max(0,t-d)$ at Manhattan distance $d$. Every receiver, including a tower site, must receive at least $r$ in total. How sparse can the towers be?

On the infinite square grid, the exact minimum densities are **$3/17$ for $(t,r)=(3,3)$** and **$2/9$ for $(3,4)$**. On a $16\times16$ board, the minimum number of towers for $(3,3)$ is **53**. The paper gives general formulas and classifications. The companion Lean project lets readers check the formal statements and their proofs.

| Edition | Contents |
| --- | --- |
| [Full preprint · v2.0.0](https://github.com/fly-ctrl/broadcast-domination/releases/tag/v2.0.0) | [Paper](full/broadcast-domination-full.pdf) · [LaTeX](full/broadcast-domination-full.tex) · [Proof data and computational checks](full/README.md) |
| [Formal supplement · lean-v1.0.0](https://github.com/fly-ctrl/broadcast-domination/releases/tag/lean-v1.0.0) | [Lean sources](lean4/Broadcast/) · [Printed types](lean4/evidence/statements.txt) · [Evidence ZIP](https://github.com/fly-ctrl/broadcast-domination/releases/download/lean-v1.0.0/broadcast-domination-lean-v1.0.0.zip) · [SHA-256](https://github.com/fly-ctrl/broadcast-domination/releases/download/lean-v1.0.0/broadcast-domination-lean-v1.0.0.zip.sha256) |
| [Two earlier notes · v1.0.0](https://github.com/fly-ctrl/broadcast-domination/releases/tag/v1.0.0) | [Counterexamples](counterexamples/README.md) · [The finite square](square16/README.md) |

The formalization uses the paper at commit [`a280e2711d772384579a3c5173f4306f740f7dcb`](https://github.com/fly-ctrl/broadcast-domination/tree/a280e2711d772384579a3c5173f4306f740f7dcb/full). The article is a research preprint. Neither the paper nor the formalization has undergone independent human peer review.

## Theorems A–I in Lean

The links in the first column go to the actual declarations in the namespace `Broadcast.Paper`. The last column counts distinct project modules reached from each declaration, including type dependencies. The rows overlap.

| Theorem | Scope of the formal claim | Replayed / reached |
| --- | --- | ---: |
| [A](lean4/Broadcast/Results.lean#L14) | Grid and plane bounds, exact unrestricted densities for $2t-r\ge80r$, and classification of doubly periodic optimizers in the stated ranges. | 64/64 |
| [B](lean4/Broadcast/Results.lean#L40) | Exact grid formulas for demands 3 and 4, doubly periodic minimizers, sequence constructions and stability at $(3,3)$. | 173/173 |
| [C](lean4/Broadcast/ResultC.lean#L9) | Rectangle lower bounds for sides at least 8, two-sided bounds and counterexamples for sides at least 16, and the exact $16\times16$ minimum. | 170/170 |
| [D](lean4/Broadcast/Results.lean#L55) | For $t\ge3$, constant raw grid signal is equivalent to axis periods of $2t$ and equal counts in four families of lines. | 31/31 |
| [E](lean4/Broadcast/Results.lean#L63) | Optimal single lattices in the plane for real $0<r\le t$, including both families of equality cases. | 37/37 |
| [F](lean4/Broadcast/Results.lean#L73) | Two-coset constructions for integer $t=r\ge4$, with grid and plane densities and comparisons. | 47/47 |
| [G](lean4/Broadcast/Results.lean#L93) | Optimal single integer lattices and equality cases for integer $t\ge3$ and $2\le r\le t$. | 58/58 |
| [H](lean4/Broadcast/Results.lean#L100) | Parameter ranges in which two cosets strictly improve on every feasible single integer lattice. | 72/72 |
| [I](lean4/Broadcast/Results.lean#L111) | Optimal standard congruence patterns in the range of G, including ties and a realizing modulus and slope. | 88/88 |

For example, put $D=2t-r$. When $D\ge80r$, Theorem A gives $2/(D^2+F(r))$ on the integer grid for $r\ge2$ and $2/(D^2+r^2/4)$ in the plane for real $r>0$. With $m=\lfloor r/2\rfloor$, the grid correction is $m^2$ if $m$ and $r$ have the same parity, and $m^2-1$ otherwise. The grid classification in A also requires $r\ge4$. Unrestricted optimality near $r=t$ remains open in general.

See the [direct definitions](lean4/Broadcast/Original.lean), [detailed theorem map in Chinese](lean4/THEOREMS.md), [English audit](lean4/AUDIT.en.md) and [41 traced statements](lean4/evidence/claim-coverage.csv) for the exact scope and dependencies.

## What the kernel checked

The Lean 4.33.1 kernel checked the formal counterparts of **all nine main theorems**. All **551 project modules** were built from source and received an additional replay in separate processes, in disjoint batches of 473 and 78. Each replay used the same Lean kernel version and the module's existing imports. The pinned upstream libraries remain trusted inputs. No second kernel implementation was used.

The proofs use no `sorry`, `admit`, `native_decide` or newly introduced mathematical axioms. Each main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. See the [5,392 named axiom reports](lean4/evidence/axioms.txt), [declaration inventory](lean4/evidence/inventory.txt) and [per-module replay records](lean4/evidence/replay-records.csv).

For Theorem C, the [53-tower witness](lean4/Broadcast/Square.lean) proves the upper bound. The [minimum proof](lean4/Broadcast/ExactC.lean) uses a separate four-corner lower bound. All 80 square blocks used in that proof have been replayed.

### Verify the supplement

To inspect the checksums and recorded results offline, run the following from the repository root with Python 3.9 or later.

```sh
cd lean4
python3 -B check_evidence.py
```

To check the mathematics yourself, follow the [build instructions](lean4/VERIFY.en.md) to prepare Lean 4.33.1 and the locked dependencies. Then run these commands from `lean4/` in a fresh working copy. The guide includes a short check of the witness using Lean alone. The full build and replay can take hours.

```sh
python3 -B verify.py build
python3 -B verify.py audit
python3 -B verify.py replay
```

The [supplement archive](https://github.com/fly-ctrl/broadcast-domination/releases/download/lean-v1.0.0/broadcast-domination-lean-v1.0.0.zip) reproduces `lean4/` byte for byte, including the original preparation notes. The release status and license terms for this edition are given here and in the [published release](https://github.com/fly-ctrl/broadcast-domination/releases/tag/lean-v1.0.0). The archive SHA-256 is `b5517933ecd73bbc9d41801c42907b3d3bcd2591d768d7c411de98818a3e1d42`.

## Earlier notes

The full paper incorporates these two papers from [v1.0.0](https://github.com/fly-ctrl/broadcast-domination/releases/tag/v1.0.0). The links in the first column use the original commit. Both note directories are also included unchanged.

| Earlier publication | Already established | Extension in the full paper |
| --- | --- | --- |
| [Three Counterexamples in Broadcast Domination on the Square Grid and the Plane](https://raw.githubusercontent.com/fly-ctrl/broadcast-domination/fce99cc41e7549bc2b557dd61881d858eeafbab3/counterexamples/counterexamples.pdf) | The $3/17$ upper bound, the symmetric gap construction and the counterexamples for fixed demand two and for the plane. [Local copy](counterexamples/README.md) | Matching lower bound, periodic classification and stability at $(3,3)$, as well as the long-range formula and strict comparison for every fixed integer demand at least two. |
| [The Exact (3,3) Broadcast Domination Number of the 16 × 16 Grid](https://raw.githubusercontent.com/fly-ctrl/broadcast-domination/fce99cc41e7549bc2b557dd61881d858eeafbab3/square16/square16.pdf) | The minimum is 53. A witness contradicts the value 60. Exhaustive searches exclude 52 or fewer. [Local copy](square16/README.md) | An upper bound for every rectangle with both sides at least 16 and a boundary lower bound when both sides are at least eight. |

## Check the full paper offline

From the directory containing this file, use Python 3.9 or later and a C++17 compiler with unsigned 128-bit integers. No external Python packages are required for the mathematical checks.

~~~sh
python3 -I -B full/verify.py
~~~

Expect `PASS 41 runs` followed by the elapsed time. The driver builds in a temporary directory. The [guide](full/README.md) separates the finite proof checks, supplementary tests and independently implemented recomputations. To verify the [repository checksums](SHA256SUMS), run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` here.

## Contributions and status

**fly-ctrl** is the Project Organizer and Repository Maintainer. The organizer set the research brief and resource limits and maintains the public record.

The project records identify **GPT-6.3 Astra Persistent**, used through OpenAI Codex, as the system that developed the mathematical constructions, counterexamples and proof arguments and produced the verification programs. AI assistance also supported the revision, preparation and checking of the papers, the additional implementations, the Lean formalization and its verification.

The results have not undergone independent human proof verification or peer review. Formal verification establishes the precise Lean statements under the stated assumptions. Some proofs follow different arguments from the paper. Kernel acceptance does not certify every informal step in the article, the correctness of all external programs or global priority. Readers should compare the formal definitions and quantifiers with the text.

## Licenses

These terms apply only to rights the licensor holds and can lawfully grant. Third-party material remains subject to its own terms. No exclusive rights are asserted over mathematical facts, ideas or other material that is free of such rights.

| Material | Terms |
| --- | --- |
| Python and C++ software, Lean source code and proof scripts, including the verification and figure programs | [MIT License](#mit-license) |
| Papers and documentation, including PDFs, LaTeX sources, figures and README files | [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) |
| Original mathematical constructions and certificates, including the grid placements, masks, residue patterns, lattice parameters, JSON tables, embedded Lean certificate data and checksums | [CC0 1.0 Universal](https://creativecommons.org/publicdomain/zero/1.0/) |

For CC BY 4.0 material, credit the relevant paper by title, identify fly-ctrl as Project Organizer and Repository Maintainer, link to the [repository](https://github.com/fly-ctrl/broadcast-domination) at the version used and to [the license](https://creativecommons.org/licenses/by/4.0/), and indicate any changes. For the notes use the [original version](https://github.com/fly-ctrl/broadcast-domination/tree/fce99cc41e7549bc2b557dd61881d858eeafbab3). The CC0 dedication applies to the underlying constructions and certificate data, including when reproduced in the papers.

In Lean files that combine code and data, the MIT license applies to the code and proof scripts, and the CC0 dedication applies to the original constructions and certificate data they contain. The supplement documentation is covered by CC BY 4.0. Lean, Mathlib and other upstream dependencies retain their own terms.

### MIT License

Copyright (c) 2026 fly-ctrl

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
