# Three Counterexamples in Broadcast Domination on the Square Grid and the Plane

[The note](counterexamples.pdf) gives three proofs that can be read without software.

1. A period-17 pattern separates the demand-three density at strength three from the demand-one density at strength two. This addresses the first equality in [Drews, Harris and Randolph, Conjecture 2](https://doi.org/10.1016/j.dam.2018.08.009), also [preprint Conjecture 1](https://arxiv.org/abs/1711.11116). Only an upper bound of 3/17 is used.
2. A tilted lattice gives a strict comparison at fixed demand two for every integer strength at least three. This contradicts the eventual equality proposed in [Herrman and van Hintum, Conjecture 8](https://arxiv.org/abs/1912.11560).
3. The same geometry contradicts the first equality in Conjecture 12 of that preprint for every real demand in (0,1]. The note counts towers per unit area in the original Manhattan plane.

## Optional arithmetic checks

From this directory, with Python 3.9 or newer, run

```sh
python3 -I -B verify.py
```

This checks all 17 residues and every grid coset for the second construction at integer strengths 3 through 24 before increasing strength by one. The proof for all strengths and the continuous result are in the note. No solver or network is needed.

The TeX source contains both illustrations. Run `pdflatex counterexamples.tex` with a full TeX Live installation to typeset the paper. Verify the distributed files with `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`.

## Provenance

The human organizer chose the research brief and resource limits. The project reports using GPT-6.3 Astra Persistent through OpenAI Codex for the research. AI also prepared this note and the arithmetic checks. The note makes no claim of priority or independent human review.
