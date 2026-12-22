# Reproducing the full research paper

**[Broadcast Domination on the Square Grid and in the Plane](broadcast-domination-full.pdf)** · [TeX](broadcast-domination-full.tex) · [Seven figures](art/plates.pdf) · [Checksums](SHA256SUMS) · [Contributions and licenses](../README.md#contributions-and-status)

The paper contains the reductions and the proofs. This directory is sufficient for the computations. The two [earlier notes](../README.md#earlier-notes) are cited at their original commit and are included beside this directory for reference. The project first made the finite square result and the three initial counterexamples public in those notes.

## One command

In this directory, use Python 3.9 or later and a C++17 compiler with unsigned 128-bit integer support, such as GCC or Clang. A Unix-like environment with a writable, executable temporary directory is assumed. No network, solver, external Python packages or floating-point tolerances are needed for verification. Use a standard Python build with assertions enabled.

~~~sh
python3 -I -B verify.py
~~~

The driver copies the proof files to an empty temporary directory, compiles eight executables, regenerates four lists of equality stars and compares all four lists across implementations. A failed check stops the run. Success ends with `PASS 41 runs` and elapsed time. To choose a compiler use `--cxx clang++` or set `CXX` to the executable name. Allow a few minutes on a recent desktop. The actual time depends on the processor and compiler.

For integrity, run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` in this directory. The list covers every other distributed file here. It does not cover the temporary lists or executables, which are regenerated each time.

## What the checks establish

| Command suffix | Runs | Purpose |
| --- | ---: | --- |
| `--only proof` | 25 | Primary finite proof obligations, including the finite square and the direct lattice searches |
| `--only support` | 10 | Tables, additional bounds, arithmetic and checks at selected parameter values |
| `--only audit` | 6 | Fresh implementations of the local calculations, geometry, polynomial identities and integer lattice enumeration |
| `--only audit --no-spacing` | 6 | The same audit, with the spacing filter completely disabled for the finite lattice enumeration |

Running only the audit computes all its own lists. The comparison against the primary lists requires the combined run. The flag `--no-spacing` also works on the combined run. The independent paths share definitions, some mathematical reductions and the input tables. They were implemented within the same project. A successful run does not replace the limit, geometry, compactness, equality or propagation arguments.

| Theorem | Required mathematical argument | Role of computation |
| --- | --- | --- |
| A | Periodization, rectangular gaps, overlap charges and parity | Inequality checks and small examples are supplementary. |
| B | Shell payments, redistribution and propagation for large strengths. Separate small cases. | Four complete local inequalities, tight lists, matching on all overlaps and finite propagation tests at strengths three and four. |
| C | Edge extension by 17, cancellation, quarter costs and partition of completions | Full boundary checks, representative rectangles and the 16 by 16 enumeration. |
| D | A periodicity theorem, algebraic integers, character zeros and compactness | Small tori and direct signal tests are diagnostic. |
| E | A consecutive-pair integral and the determinant bound | Both short endpoint tables also appear in the proof. |
| F | The compatible order of moving edges and continuation | Finite endpoint and ordering checks. |
| G | Pair excess, rounded probes and two determinant optimizations | Construction cells, the projection argument over closed boxes and the finite exceptions. |
| H | The centering symmetry and the residue comparison | Four parameter boxes and the small shifted patterns. |
| I | Primitive projections, nearest coprime integers and the loss estimates | The remaining construction box and finite standard optima, with a separate search in the original coordinates. |

## Individual commands

The commands below are optional if the driver is used. They assume a fresh working copy of this directory and leave generated files in it. The C++ decoders expect the supplied JSON schema, integer ranges and key order. Keep the files together. Each count below is a mathematical checkpoint or a number of search nodes. None is a time estimate.


### Finite example and the two basic cyclic patterns

~~~sh
python3 -I -B finite.py 16.txt
c++ -std=c++17 -O3 square16.cpp -o square16
./square16 16.txt
python3 -I -B cyclic.py
~~~

The receiver counts at signal levels 3 through 6 on the square are 141, 95, 16 and 4. The C++ program checks the witness and a positive completion control. Its proof of the lower bound then uses only the grid definition, generating 27581 oriented halves, 455958 ordered triples and 1928559138 completion nodes. Omitting the file argument skips the positive control. The cyclic program covers one full set of receiver residues for each infinite pattern.

### Exceptional densities and periodic minimizers

~~~sh
python3 -I -B verify17.py
c++ -std=c++17 -O3 partition17.cpp -o partition17
./partition17 shares.json
python3 -I -B rigidity.py stars33.txt
c++ -std=c++17 -O3 partition34.cpp -o partition34
./partition34 waste34.json stars34.txt
python3 -I -B verify34.py waste34.json stars34.txt
python3 -I -B verify4.py waste43.json
python3 -I -B verify4.py waste.json
c++ -std=c++17 -O3 partition4.cpp -o partition4
./partition4 waste43.json stars43.txt
./partition4 waste.json stars44.txt
python3 -I -B rigidity4.py 3 stars43.txt
python3 -I -B rigidity4.py 4 stars44.txt
~~~

| Strength, demand | Exact density | Certificate | Principal checkpoints |
| --- | --- | --- | --- |
| 3, 3 | 3/17 | `shares.json` | 57402 minimal supports, 849 tight stars with tight receivers, 12 surviving stars and 68 periodic models |
| 3, 4 | 2/9 | `waste34.json` | 738 tight stars, 20 after two rounds, 288 crossing tests |
| 4, 3 | 1/13 | `waste43.json` | 17800 tight stars, 2 after two rounds |
| 4, 4 | 1/10 | `waste.json` | 1932 tight stars, 10 after two rounds |

Sections 12 to 14 specify the integer units, symmetry, reversal and transfer signs. A star describes the occupied and vacant sites near one tower. The Python and C++ lower-bound checks use different decompositions of the local possibilities. The C++ partitions account for all $2^{40}$ or $2^{84}$ assignments, including infeasible ones. Separate overlap checks establish propagation. The strength-four classifications require the regenerated star lists. At strength three and demand four the primary programs also compare the entire lists. The new audit compares all four. The Python classification for this case reuses tuple utilities from `rigidity.py`.

### Finite rectangles

~~~sh
python3 -I -B rectangles.py
python3 -I -B check_edges.py
c++ -std=c++17 -O3 partition_edge.cpp -o partition_edge
./partition_edge shares.json edge.json
~~~

Section 15 reduces the upper bound for both sides at least 16 to the local validity of `corners.json` and 289 residue pairs. Two uniform templates give 54 towers on the smallest square. The separate 53-tower optimum uses different choices. The lower bound for both sides at least eight uses the interior certificate `shares.json` and side and corner charges in `edge.json`. Each implementation checks 935399276544 assignments over 14 boundary cases. The programs reuse their respective interior decoders from `verify17.py` and `partition17.cpp`.

### Plane, integer lattices and standard patterns

~~~sh
python3 -I -B check_plane.py
python3 -I -B check_diagonal.py
python3 -I -B check_cone.py
python3 -I -B check_grid_lattice.py
python3 -I -B check_pair.py
python3 -I -B check_standard_cone.py
c++ -std=c++17 -O3 small_lattice.cpp -o small_lattice
./small_lattice
python3 -I -B standard.py
~~~

| Sections | Check | Role |
| --- | --- | --- |
| 20–23 | `check_plane.py` | Both 36-entry tables of Section 20 and an alternate scaling with 324 classes |
| 24 | `check_diagonal.py` | Four initial cases and sixteen compatible orders of support lines, 2559380 endpoint tests |
| 25 | `check_cone.py` | Exact subdivision of a three-dimensional parameter box, 222 parameter vertices, 42054 receiver tests |
| 26–28 | `check_grid_lattice.py` | All strengths at least 64 via 34363 nodes in an integer interval argument, plus small constructions |
| 29 | `check_pair.py` | Four parameter boxes and 51886 receiver tests, also 19 small gains and the exception at (6,6) |
| 31 | `check_standard_cone.py` | 37 vertices and 8152 receiver tests for the third standard construction |
| 26–31 | `small_lattice.cpp` | 7179516 single-lattice candidates, 97 equalities, then 3461544 candidates with primitive projection for the standard comparison |
| 31 | `standard.py` | Constructive check for all 1952 pairs with $3\le t\le63$ and $2\le r\le t$ |

The two later parameter-box programs load the subdivision routine from `check_cone.py`. The continuum reductions require the concavity and ordering arguments in the text. Checking a finite sample of strengths alone would not establish the unbounded results.

### Additional checks

~~~sh
python3 -I -B check_family.py
python3 -I -B check_geometry.py
python3 -I -B check_shell.py
python3 -I -B check_short.py
python3 -I -B check_uniform.py
python3 -I -B check_periodic.py
python3 -I -B check_standard.py
python3 -I -B check_residues.py
python3 -I -B check_standard_classes.py
python3 -I -B check_lattice.py
~~~

These programs cross-check the arithmetic, short finite tables, signs and representative examples in the direct proofs. The shell test uses halves, which are exact binary fractions. The standard-pattern scan in `check_standard.py` reconstructs 13 diagonal entries of [2, Table 1] by trying every possible index from the mass bound downwards and testing all slopes. Ten admit better unrestricted constructions. All claims of strict comparison refer to the class and parameter range specified in the manuscript.

The final program also gives a separate interval proof of the determinant bound in Theorem E for unit strength and demand. With the basis of Section 21, let $H=pw+qz\ge81/64$. Then $p\le1$ and $H\le4/3$. On the line $py-qx=H/2$, any supplying tower has $py-qx$ an integer multiple of $H$. Thus $H/2<p+q\le2p$, giving $p>81/256>1/4$ and $w<1024/243<17/4$. For receivers in the unit square about zero, supplying centers lie in the open square of radius two. The inverse basis gives index magnitudes at most eight and three. With the nine probes in the file the checker rejects impossible boxes or proves the three projections of Section 26, with $C=3$, on each remaining box. There are 33263 nodes. The second-branch maximization of Section 23 works for $w\ge p$ here, since $w\ge\sqrt{H/2}>3/4$. This gives $H\le81/64$.

## Using the constructions

~~~sh
python3 -I -B periodic.py 13 8 3
python3 -I -B standard.py 8 8
python3 -I -B standard.py 120 12
python3 -I -B rectangles.py 16 16
~~~

The first example takes a standard pattern $(d,e)$ and demand and returns its least strength. The next two return a standard pattern $(d,e)$ of largest possible index, given strength and demand. The last prints one finite rectangle from the two uniform templates. Output orientation can differ by a grid symmetry.

## Independent calculations

~~~sh
c++ -std=c++17 -O3 audit_walk.cpp -o audit_walk
python3 -I -B audit_local.py ./audit_walk
python3 -I -B audit_rectangle.py
python3 -I -B audit_cells.py
python3 -I -B audit_identities.py
python3 -I -B audit_intervals.py
c++ -std=c++17 -O3 audit_hnf.cpp -o audit_hnf
./audit_hnf
~~~

* `audit_local.py` reconstructs events, prices and masks from the JSON tables. Strength three uses a different site order and two conditional minima per receiver. At strength four `audit_walk.cpp` branches on the first extra supplier of a deficient receiver. It also accounts for the assignments without any such supplier. The four lists contain 849, 738, 17800 and 1932 stars before any overlap test. The surviving counts are 12, 20, 2 and 10. A 6 by 6 displacement cell covers each of the 18 relative classes twice, giving 576 crossing tests in the second case. All 14 boundary regions are checked again.
* `audit_rectangle.py` builds all 9826 representative boards, packing the signal sums for 17 separate phases as base-64 digits, and checks 19652 changes in counts when one side grows by 17. Their continuation to all larger sizes uses the proof in Section 15.
* `audit_cells.py` checks 154 endpoint vertices for E, the ordering of every pair of labeled lines and 140089 support vertices for F, then 482 parameter vertices and 102092 receiver tests for G, H and I. It computes vertices by intersecting triples of planes, independently of the incremental subdivisions in the primary programs.
* `audit_identities.py` compares rational polynomial coefficients in 35 equalities, including the full loss identity of Section 28. `audit_intervals.py` uses a different grid of probes, one extra moving probe, and bounds affine differences before allowing for rounding. Its closed-box argument has 50881 nodes, including internal nodes.
* `audit_hnf.cpp` uses the horizontal Hermite normal form in the original Manhattan coordinates. For 1952 pairs it screens 258783219 forms in the relevant index ranges. A necessary spacing test leaves 44338732, and a necessary direct row test leaves 2514262 for full scans. With the optional command `./audit_hnf --no-spacing` all 258783219 forms go straight to the row test and 28575820 require full scans. The two routes find the same maximizing lattice sets, totaling 9571 forms, and 8788 best standard slopes across the parameter pairs, retaining orientations. Both verify the two-coset cases below the large-parameter threshold. A full scan stops early upon finding a deficient receiver.

Section 32 explains why the audit covers the stated domains. The mathematical proofs of A, D and E can be read without running these programs.

## Rebuild the paper

The supplied `art/plates.pdf` is the only figure input. Use pdfLaTeX with the packages in the source preamble, including Latin Modern, the AMS packages, graphics, xcolor, booktabs, tabularx, fancyhdr, geometry and hyperref. In a fresh copy, run the following twice to resolve links and page numbers.

~~~sh
SOURCE_DATE_EPOCH=1797811200 FORCE_SOURCE_DATE=1 TZ=UTC pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error broadcast-domination-full.tex
~~~

The fixed epoch is for deterministic typesetting. A different TeX installation can change the PDF bytes or pagination. The source and certificate data are independent of this build. To regenerate the figures separately, use `python3 -I -B art/draw.py` in a copy containing `16.txt`. The optional generator uses ReportLab with its bundled Vera fonts. The supplied figures were built with ReportLab 4.4.10. No Python packages are needed to build the paper from the included figures.

## Attribution

The [repository notice](../README.md#licenses) includes the full MIT license for the code. The paper and figures are under CC BY 4.0. The original constructions and certificate data are under CC0 1.0. These terms cover only lawfully grantable rights. The contributions and limitations on page 1 of the paper apply to this material.
