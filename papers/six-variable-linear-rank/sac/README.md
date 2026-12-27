# Ordered quotient maps and the six-variable linear rank cone

**27 December 2026 · AI-assisted research drafts for review**

[Six-variable paper](Six-Ordered-Maps.pdf) · [Method](Recursive-SAC-Rank.pdf) · [Complete review bundle](https://github.com/jacobalansussman/mathslop/raw/main/papers/six-variable-linear-rank/sac/Six-SAC-review.zip) · [Original research](https://github.com/jacobalansussman/mathslop/tree/main/papers/six-variable-linear-rank/archive)

## What changed

The question is whether the closed cone of rank tables of six subspaces over all fields is polyhedral. **This work leaves that question open.** We prove strict improvements between finite outer tests.

$$
\mathcal L_6\subseteq\mathcal O\subsetneq\mathcal E\subsetneq\mathcal Q_6.
$$

* $\mathcal Q$ tracks dimensions on each quotient complex, deletion and merge exact sequences, and complementary duality. It already gives $\mathcal L_5$ by comparison with [Dougherty, Freiling and Zeger](https://arxiv.org/abs/0910.0284). The checker verifies the 28 representative combinations in the published numbering indicated in the method paper.
* $\mathcal E$ adds rank inequalities on arrangements obtained from the cochain images and the three-versus-three cuts. Section 7 of the six-variable paper gives a strict witness and a five-row proof. Both $\mathcal E$ and $\mathcal O$ recover the earlier dihedral and two-triple sections.
* $\mathcal O$ adds inequalities for maps along chains of contractions. The cyclic witness and its dual satisfy $\mathcal E$, all separate requests for a common intersection, all five-label reductions described in Section 2, and all permutations of the 97 archived inequalities. A single composition term in each of two 13-term sums excludes the witness. With duality and permutation this accounts for **four disjoint orbits of 720 labeled facets**. Each normal has a 62-dimensional span of tight representable vectors in the full 63-dimensional space. The count measures proof strength. No claim of first discovery of these facets is made.

One concrete limitation is now visible. For a fixed cohomological degree and fixed blocks, the ordered tests realize abstract map ranks on a cube with at most three free labels, after scaling rational data. At four labels an impossible assignment can pass. The same observed table has a binary realization and a second lift satisfying every additional branching test used here. This distinguishes exclusion of a lift from exclusion of a rank table. A completeness argument would have to construct one arrangement compatible across the diagrams, or use a different finite description. A nonpolyhedrality argument by facets still needs infinitely many distinct facets.

## Reproduction

Run in this folder with Python 3.10 or newer, assertions enabled. No solver, network connection or third-party Python package is required. Search involved numerical linear programming. The supplied checks use exact arithmetic, including the tests of the printed formulas. File hashes refer to the distributed files before local recompilation.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B check.py > run.txt
diff -u verified.txt run.txt
~~~

Build each draft with TeX Live including AMS classes, Latin Modern, geometry, booktabs, xcolor and hyperref. Keep head.tex in the same directory.

~~~sh
for paper in Recursive-SAC-Rank Six-Ordered-Maps
do
  pdflatex -no-shell-escape -halt-on-error "$paper.tex"
  pdflatex -no-shell-escape -halt-on-error "$paper.tex"
done
~~~

## Certificate guide

| Files | Role |
| --- | --- |
| [model.py](model.py), [paths.py](paths.py), [fork.py](fork.py) | Generate the linear forms, the constraints for composition and the additional branching inequality. |
| [check.py](check.py), [verified.txt](verified.txt) | Check the full inequalities, lifts, permutation orbits, tight spans, example matrices and recent calculations. |
| [five-facets.json](five-facets.json), five.json.z | Five-label comparison, 464 single-request lifts and 1,750 two-request lifts. The compressed file contains zlib-compressed JSON. |
| [proofs.json](proofs.json), [Jproof.json](Jproof.json), [pathfull.json](pathfull.json), [fork.json](fork.json) | Rational row combinations, cyclic and dihedral lifts, the two 13-term proofs, and two assignments above one realizable table. |
| [slices.py](slices.py), D.json, S.json, stock.json | Earlier section checker and data, and column matrices from the previous facet checks. See the archive for the proofs of the realization recipes. |

Subset masks use A as bit zero. Combinations use triples of zero-based row number, positive numerator and positive denominator in the regenerated order. A lift stores its positive denominator and integer coordinates. For an independently readable description of the 13 terms, see page 3 of [Six-Ordered-Maps.tex](Six-Ordered-Maps.tex) when compiled. The general theory is in [Recursive-SAC-Rank.tex](Recursive-SAC-Rank.tex).

The historical claim that dihedral rows 69 and 71 pass the prescribed two-step test depends on the earlier [Six-ranks-checks.zip](https://github.com/jacobalansussman/mathslop/raw/8f6ac5e5d3e2152508f3c81106dbb1e28ffcf7c8/papers/six-variable-linear-rank/archive/Six-ranks-checks.zip). Its separate reproduction uses a C++17 compiler and Python. The unit deficit itself is verified in this folder. The checks do not constitute formal verification or independent peer review.
