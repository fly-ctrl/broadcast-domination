# Broadcast domination on the square grid and in the plane

A tower of strength $t$ contributes $\max(0,t-d)$ at Manhattan distance $d$. At every receiver, including a tower site, the sum must reach the demand $r$. How sparse can the towers be?

**[Read the full research paper](full/broadcast-domination-full.pdf)** · [LaTeX source](full/broadcast-domination-full.tex) · [Proof data and reproduction guide](full/README.md) · [File checksums](SHA256SUMS)

## Main results and limits

* On the infinite square grid the minimum densities at $(3,3)$ and $(3,4)$ are $3/17$ and $2/9$. The paper gives the full formulas for demands three and four and classifies the doubly periodic minimizers.
* Put $D=2t-r$. For $D\ge 80r$ the unrestricted optimum is $2/(D^2+F(r))$ on the integer grid for $r\ge2$ and $2/(D^2+r^2/4)$ in the plane for real $r>0$. With $m=\lfloor r/2\rfloor$, the grid correction is $m^2$ if $m$ and $r$ have the same parity, and $m^2-1$ otherwise.
* On the grid, at integer strength $t\ge3$, constant raw signal has an exact description by four families of line counts on the torus of side $2t$.
* The single-lattice problem is solved for $0<r\le t$ in the plane, and for integers $t\ge3,\ 2\le r\le t$ on the grid. The paper also gives the best standard congruence pattern in the latter range. Two translates of a common lattice can improve on every single lattice. General unrestricted optimality near $r=t$ remains open.
* For finite rectangles the paper gives bounds for entire families. The $16\times16$ result below is a separate exact computation.

The reading guide on page 2 links each of the nine main statements to its proof. Section 32 identifies the finite certificates and the parts of the argument that need mathematical review.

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

Expect `PASS 41 runs` followed by the elapsed time. The driver builds in a temporary directory. The [guide](full/README.md) separates the finite proof checks, supplementary tests and independently implemented recomputations. For integrity use `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` here.

## Contributions and status

**fly-ctrl** is the Project Organizer and Repository Maintainer. The organizer set the research brief and resource limits and maintains the public record.

The project records identify **GPT-6.3 Astra Persistent**, used through OpenAI Codex, as the system that developed the mathematical constructions, counterexamples and proof arguments and produced the verification programs. AI assistance also supported the revision, preparation and checking of the papers and the additional implementations.

These are research preprints. The results have not undergone independent human proof verification or peer review. Separate programs share definitions, proof data and some reductions. Reproducing the calculations cannot certify the entire argument or establish global priority.

## Licenses

These terms apply only to rights the licensor holds and can lawfully grant. Third-party material remains subject to its own terms. No exclusive rights are asserted over mathematical facts, ideas or other material that is free of such rights.

| Material | Terms |
| --- | --- |
| All Python and C++ software, including the verification and figure programs | [MIT License](#mit-license) |
| Papers and documentation, including PDFs, LaTeX sources, figures and README files | [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) |
| Original mathematical constructions and certificates, including the grid placements, masks, residue patterns, lattice parameters, JSON tables and checksum data | [CC0 1.0 Universal](https://creativecommons.org/publicdomain/zero/1.0/) |

For CC BY 4.0 material, credit the relevant paper by title, identify fly-ctrl as Project Organizer and Repository Maintainer, link to the [repository](https://github.com/fly-ctrl/broadcast-domination) at the version used and to [the license](https://creativecommons.org/licenses/by/4.0/), and indicate any changes. For the notes use the [original version](https://github.com/fly-ctrl/broadcast-domination/tree/fce99cc41e7549bc2b557dd61881d858eeafbab3). The CC0 dedication applies to the underlying constructions and certificate data, including when reproduced in the papers.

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
