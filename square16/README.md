# The Exact (3,3) Broadcast Domination Number of the 16 × 16 Grid

Read [square16.pdf](square16.pdf) for the definition, witness and computer-assisted lower bound. The comparison concerns [Blessing et al., Theorem 3.11](https://doi.org/10.1016/j.dam.2015.02.005). The graph has free boundaries. Each tower occupies one distinct vertex.

## Quick check of the counterexample

From this directory, using Python 3.9 or newer, run

```sh
python3 -I -B verify.py --board-only
```

The board in `16.txt` has 53 towers marked with #. Counting by receivers gives signal 3, 4, 5 or 6 at 141, 95, 16 and 4 sites respectively. The script also removes each tower in turn and checks for deficient receivers. The included `finite.py` independently sums contributions by tower. The witness alone contradicts the predicted 60. Single deletions test the checker and cannot establish minimality.

## Exhaustive check of the exact value

Run the following command on a Unix-like system with GCC or Clang supporting C++17, unsigned 128-bit integers and the bit operations used in the sources. The default compiler is `c++`. Set CXX to an executable path if needed.

```sh
python3 -I -B verify.py
```

The driver includes the quick check, compiles in a temporary directory and runs both binaries sequentially. No solver or network is needed. Each program uses the board as a positive control, then searches for any feasible placement of at most 52 towers. The lower-bound searches can also be run without the board argument.

| Calculation | square16.cpp | square16-audit.cpp |
|---|---:|---:|
| Oriented halves | 27,581 | 27,581 |
| Ordered triples | 455,958 | 455,958 |
| Locally viable triples | 399,668 | 399,668 |
| Completion nodes | 1,928,559,138 | 1,299,242,970 |
| Completion at budget 52 | None | None |

The two implementations share the quadrant reduction. The first uses a four-state cut calculation. The second enumerates cut masks and changes the receiver order during completion. The counts provide checkpoints for reproducibility. The justification for completeness is in Sections 2–4 of the paper.

## Files and provenance

The TeX source contains its figure. Run `pdflatex square16.tex` with a full TeX Live installation to typeset the paper. Verify the distributed files with `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`.

The human organizer chose the research brief and resource limits. The project reports using GPT-6.3 Astra Persistent through OpenAI Codex for the research. AI also prepared the note and verification materials. The second program is a separate implementation of the same argument. No independent human review or priority claim is implied.
