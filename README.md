# Broadcast domination on the square grid and the plane

Two research notes study placements of towers that deliver a prescribed signal at every receiver. A strength-$t$ tower at Manhattan distance $d$ contributes $\max(0,t-d)$ units of signal. Contributions add.

| Research note | Main result | How to check |
| --- | --- | --- |
| [Three Counterexamples in Broadcast Domination on the Square Grid and the Plane](counterexamples/counterexamples.pdf) | A period-17 placement gives density at most 3/17 for (3,3) on the infinite grid. A tilted lattice gives two further strict inequalities on the grid and in the plane. | [Proofs and optional arithmetic checks](counterexamples/README.md) |
| [The Exact (3,3) Broadcast Domination Number of the 16 × 16 Grid](square16/square16.pdf) | The minimum is 53. The placement alone contradicts the published value 60. Two exhaustive implementations rule out 52 or fewer. | [Board and lower-bound calculations](square16/README.md) |

## Reproduce the results

Run these commands from the repository root with Python 3.9 or later. The first checks the 17 residue classes and a finite range of lattice examples. The second checks the 53-tower board. The general density arguments appear in the first paper.

```sh
python3 -I -B counterexamples/verify.py
python3 -I -B square16/verify.py --board-only
```

For the full computer-assisted proof, use GCC or Clang with C++17 and unsigned 128-bit integer support. Both programs use the same mathematical reduction and different implementations.

```sh
python3 -I -B square16/verify.py
```

Each directory contains the paper, its LaTeX source and the supporting files. All checks run offline. Verify the repository files from this directory using `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`.

## Contributions and status

**fly-ctrl** is the Project Organizer and Repository Maintainer. The organizer set the research brief and resource limits and maintains the public record.

The project records identify **GPT-6.3 Astra Persistent**, used through OpenAI Codex, as the system that developed the mathematical constructions, counterexamples and proof arguments and produced the verification programs. AI assistance also supported the preparation and checking of the two notes.

The two exhaustive programs implement the same mathematical reduction. The notes have not undergone independent human proof verification or peer review. No claim of global priority is made.

## Licenses

The following terms apply only to rights the licensor holds and can lawfully grant. Third-party material remains subject to its own terms. No exclusive rights are asserted over mathematical facts, ideas or other material that is free of such rights.

| Material | Terms |
| --- | --- |
| Verification software, including the Python and C++ files | [MIT License](#mit-license) |
| Papers and documentation, including the PDFs, LaTeX sources, figures and README files | [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) |
| Original mathematical constructions and certificates, including the 53-tower placement in `square16/16.txt`, row masks, residue pattern and lattice parameters | [CC0 1.0 Universal](https://creativecommons.org/publicdomain/zero/1.0/) |

For the CC BY 4.0 materials, please credit the relevant note by title, identify fly-ctrl as Project Organizer and Repository Maintainer, link to [this version](https://github.com/fly-ctrl/broadcast-domination/tree/v1.0.0) and [the license](https://creativecommons.org/licenses/by/4.0/), and indicate any changes. The CC0 dedication applies to the underlying constructions and certificate data, including when reproduced in the papers.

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
