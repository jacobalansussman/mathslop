# Sparse graphs and cycle tests

These are two computer-assisted research drafts. The unrestricted closed six-variable linear rank cone remains open in this project.

- [Sparse-Six.pdf](Sparse-Six.pdf) proves that fixing independent spanning axes and disjoint graph components with invertible nonzero blocks gives an exposed rational polyhedral face on six labels. This includes the three-by-three array with one missing corner. The full nine-dimensional case has 21 facets and 49 rays. The proof includes a uniform repair bound for limits of conic combinations.
- [Cycle-Tests.pdf](Cycle-Tests.pdf) studies the equation $MT=T^2M$ for two transports represented by closed walks. Using only rank defects of induced cycles in the specified graph model, nine axis and graph labels are necessary and sufficient to force doubling with nonidentity $T$. This lower bound allows disjoint components in one label. It says nothing about a lower bound for nonpolyhedrality by other methods.

## Correction of 27 December 2026

The first version omitted two rectangular submatrix ranks. Its 30 facets and 36 rays describe the projection onto seven coordinates. The revised PDF, source and replay give both results. The corrected checker verifies all 63 subset ranks for each of the 49 rays in the full case.

## Replay

Download [Sparse-graphs-review.zip](Sparse-graphs-review.zip) from the repository and extract it. From the extracted directory, run the following with a recent Python 3, its standard library and assertions enabled.

```sh
shasum -a 256 -c SHA256SUMS
(python3 -B corner.py && python3 -B cycles.py) > replay.txt
diff -u verified.txt replay.txt
```

The checksum list covers the contents of the archive apart from the manifest itself. We tested the replay with Python 3.14. The two scripts check the finite parts of the proofs. The analytic and algebraic arguments are in the papers.

- `corner9.json` stores the full face and `corner.json` stores the projection. Each primitive ray comes with a simultaneous realization. `corner.py` checks the block ranks over the field of order five and verifies the two polyhedral descriptions using `exact.py`.
- `cycles.py` enumerates patterns, eliminates letters in group presentations, checks the residual relators against the list in the proof, and checks the nine-label construction.
- The full-support case invoked in the first paper has separate [certificates](../archive/Six-rank-blocks-checks.zip) and a [proof](../archive/Six-rank-blocks.pdf). These are available in the repository. The four-variable result and the prior constructions for doubling are cited in the papers.

To rebuild the papers, keep `head.tex` in the same directory and run pdfLaTeX twice on each of `Sparse-Six.tex` and `Cycle-Tests.tex`. The PDF hashes in the manifest refer to the distributed copies. No independent peer review or formal proof checking is claimed.
