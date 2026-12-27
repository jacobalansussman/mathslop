# Recursive SAC and the six-party Schmidt-rank problem

**Research drafts for review · 27 December 2026**

- [Ordered.pdf](Ordered.pdf) and [Ordered.tex](Ordered.tex) give the finite-dimensional method.
- [Returns.pdf](https://github.com/jacobalansussman/mathslop/blob/main/papers/recursive-atg/schmidt/Returns.pdf) and [Returns.tex](https://github.com/jacobalansussman/mathslop/blob/main/papers/recursive-atg/schmidt/Returns.tex) give the application in Note 55.
- [Returns-checks.zip](https://github.com/jacobalansussman/mathslop/raw/main/papers/recursive-atg/Returns-checks.zip) contains both papers, their LaTeX sources, the shared style, and the exact checks.
- [The earlier collection](https://github.com/jacobalansussman/mathslop/tree/main/papers/recursive-atg/schmidt) contains Notes 30–54.

## Intermediate spaces of triple cuts · Note 56

[Paper](../../recursive-atg/schmidt/Routes.pdf) · [LaTeX](../../recursive-atg/schmidt/Routes.tex) · [Code and output](routes/) · [Review ZIP](../../recursive-atg/Routes-checks.zip)

Factor the $BDE$ versus $ACF$ matrix through a space $L$ of its exact rank. After moving $E$ across the cut, the new rank is the input image dimension minus its intersection with the next kernel. Section 3 computes that intersection with repeated ordered projections and gives two sufficient subspace tests. The trace at the first step depends only on two partial traces on $L$.

Theorem 9 gives a warning for using this method in other problems. Even the limiting intersections can exceed their individual thresholds on every power and for every choice of inner products. All four tests can miss by unbounded factors at once on a family approaching equality in the original inequality. The unresolved step is to use the common tensor linking the four factorizations.

## What is established in Note 55

The question remains whether every nonzero tensor on six finite-dimensional sites satisfies

$$
r_{ABC}^4\le r_{AD}r_{BC}r_{EF}r_{ABE}r_{ABF}r_{ACE}r_{ACF}.
$$

Note 55, Theorem 1 proves an equivalence over every field. It suffices to test tensors symmetric under each swap within the pairs AD, BC and EF. Over the complex numbers this gives a question about dimensions of spaces of partial derivatives of triquadratic forms. Theorem 5 proves that a violation would give symmetric examples with arbitrarily long sequences of nonzero common isotropic subspaces on two sides. The polynomial example after that theorem shows why length alone is insufficient.

The finite-dimensional argument follows the ordered compositions of [Recursive SAC I](https://github.com/jacobalansussman/mathslop/blob/479dbf2c14cf37cd10f25104368450bc526333ea/papers/recursive-sac/Triangle.pdf) and the distinction between local length and individual derivative conditions in the disk example of OpenAI's SAC II. It uses ordinary linear algebra and formal differentiation. It does not rely on the proposed arithmetic triangle formula, compute arithmetic cohomology, or prove the unrestricted exponent.

## The obstruction found in the tests

On five actual integer tensors with the same eight relevant ranks, the separate flag sizes predict an intersection of 289 dimensions if one assumes independence. The true dimensions are 295, 290, 285, 285 and 290. All one-site marginals are uniform and every proper centered edge product averages to zero. The four-edge trace supplies the entire discrepancy. All five tensors satisfy the original inequality.

A proof via the trace would still need an upper bound on positive overlap relative to the available rank slack. Theorem 9 goes further. On the shift-zero example, even if the flags are recomputed on every tensor power, the normalized excess has an exponential growth rate above 1.0006. The exact bound holds for every choice of inner products and any number of repeated returns. It disproves a subexponential overlap estimate, including the version that uses only the separate square-root costs. The first-derivative bound in Section 5 of Note 55 gives a different necessary condition for the full AD rank case.

## Reproduction

Extract the review ZIP to a fresh directory. The checks use Python 3.9 or newer and the standard library. Use pdfLaTeX with the AMS classes, Latin Modern, geometry, booktabs, xcolor, hyperref and bookmark. Keep the shared style next to the sources. Run each LaTeX command three times.

~~~sh
python3 check.py > reproduced.txt
diff checks.txt reproduced.txt
pdflatex -halt-on-error -no-shell-escape Ordered.tex
pdflatex -halt-on-error -no-shell-escape Returns.tex
~~~

[check.py](check.py) checks the projection moments, disk lengths, the full rank and flag certificates for the five examples, the first-derivative identity on a six-element basis, the exact growth-rate bound, and the triquadratic construction in dimensions two through four. [checks.txt](checks.txt) records its output. The rank certificates use elimination modulo 1009. A nonzero minor modulo that prime witnesses a nonzero integer minor. The ambient and block upper bounds in Proposition 8 give equality for all eight claimed ranks. The finite tests do not verify the general proofs, which have not been independently refereed or formalized here.

