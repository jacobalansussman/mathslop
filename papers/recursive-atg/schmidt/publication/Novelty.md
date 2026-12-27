# Literature and claim audit

**27 December 2026 · Six-party Schmidt ranks · Revision of MathSlop Note 56**

The best candidate for a distinct contribution is **Theorem 9**, followed by the four-perturbation argument in **Theorem 1**. The screening located no prior paper stating the same combination of rank constraints and asymptotic estimates. That finding is evidence for a carefully qualified preprint. It cannot establish priority. The project already disclosed the construction in [Note 56](https://github.com/jacobalansussman/mathslop/blob/a85de6ef34d9f00d0a73cbb67b6bebf7b1774fcb/papers/recursive-atg/schmidt/Routes.tex), so this is a revision of that work.

## What the example accomplishes

Write $R=r_{ABC}$, $h=r_{AD}$ and $\mathcal T=\{ABE,ABF,ACE,ACF\}$. The proposed inequality is

$$
\delta=\frac{R^4}{h r_{BC}r_{EF}\prod_{I\in\mathcal T}r_I}\le 1.
$$

The first local ratio is $D_1=r_{AC}r_{BD}/(r_{ACF}r_{ACE})$. The other three are its relabelings in Proposition 3. On the constructed family, all six sites have size $n=q^4$, the target map is invertible, $h=n^2$ and all eight designated pair ranks are maximal. The four transversal ranks lie between $n^{3/2}$ and $n^{3/2}+4n$. Hence $\delta\to1$ from the permitted side while $D_i/n\to1$ for every $i$. In the same format with $h=n^2$, every tensor satisfying the inequality has $\min_iD_i\le n$. The construction therefore recovers the optimal leading constant for that minimum, even on a family approaching equality.

This rules out a uniform upper bound on the smallest of those four local ratios. It does **not** disprove the seven-term inequality, show that every local method must fail, or show that every tensor satisfying the inequality has the exhibited structure.

## Closest literature

| Item | What was already available | What to claim here |
|---|---|---|
| [Cadney, Huber, Linden and Winter, arXiv:1308.0539](https://arxiv.org/abs/1308.0539) and [Song, Chen, Sun and Hu, arXiv:2105.07679](https://arxiv.org/abs/2105.07679), Theorem 9 | Four-party rank inequalities and the missing comparison for three pair ranks. Grouping into the intersection, the two differences and the outside gives the symmetric-difference bound over the complex numbers. | Cite as prior work. Include the field-independent argument for use in this paper. Make no priority claim for the grouped inequality. |
| [Cohen, arXiv:2612.33726](https://arxiv.org/abs/2612.33726), Theorem 1 and Section II | A five-party cone description by weighted graph cuts and their coordinatewise maxima. Edge tensors, grouped powers and direct sums are already part of that framework. | The six-party question is motivated by that representation. The fixed-site perturbations impose exact simultaneous ranks inside a prescribed invertible format. The leading constant in the example requires quantitative control beyond a log-cone statement. |
| [Gross, Nesme, Vogts and Werner, arXiv:0910.3675](https://arxiv.org/abs/0910.3675), Lemmas 7 and 8 | Coefficient support algebras and commutation on an overlapping subsystem in the finite-dimensional operator-algebra setting. | Give credit for the method. Commuting coefficients alone are not a new observation. |
| [Lorenz and Barrett, arXiv:2001.07774](https://arxiv.org/abs/2001.07774), Theorem 3 | A direct sum of product maps for a tripartite unitary with two missing influences. Identify the inputs with $(E,D,F)$ and the outputs with $(B,A,C)$. | Theorem 7 starts with two opposite minimal ranks of an arbitrary invertible map and passes to simple flag quotients over an algebraic closure. Its conclusion is triangular. No assertion that off-diagonal blocks vanish, or that this is a converse characterization, is justified. |
| [Heddon, Hexagon 2612.03107](https://hexagonmath.org/pdf/2612.03107v1) and [2612.03424](https://hexagonmath.org/pdf/2612.03424v1) | Six-party flattenings, matching tensors and direct sums in a planar cut-rank functional with specific geometric weights. | A nearby six-site construction problem. The objective and allowed site geometry differ. The screened results do not supply the four-ratio estimate used here. |
| [MathSlop Note 31](https://github.com/jacobalansussman/mathslop/blob/5a48ecc60fb65d34651d634cac39e59df758d80c/papers/recursive-atg/schmidt/Three-by-three.pdf) and [Note 34](https://github.com/jacobalansussman/mathslop/blob/5a48ecc60fb65d34651d634cac39e59df758d80c/papers/recursive-atg/schmidt/Invertible.pdf) | Earlier project claims connecting the seven-term inequality to the cone and reducing general violations to invertible targets. | Neither claim is required to state the new near-equality family. The revised Theorem 1 starts from an invertible violation. Applying it to singular targets additionally depends on Note 34, Theorem 1. |

## Assessment by claim

* **Theorem 9.** Strongest candidate for the abstract and cover description. The asymptotics are simultaneous, the perturbations stay within the site dimensions, and the comparison has a sharp constant. The novelty question concerns their combination.
* **Theorem 1.** A second concrete result. The minor argument is standard. The technical point is that all four corrections fit the dimensions and cost at most $5h^m$ and $9t^m$ in the respective total rank bounds. The argument amplifies a pre-existing strict violation.
* **Proposition 3 and Theorem 4.** Useful sufficient conditions. Avoid describing the density tests as necessary and sufficient for the conjecture. The implication from one minimum uses the comparison proposition as well as rank transfer.
* **Theorems 6 and 7.** Describe rigidity of several minima. The adjacent cases use standard support extraction. The opposite case is close to existing unitary results and is best positioned as a flag version. A specialist may know a more general formulation from representation theory.
* **Formalization.** The eight Lean statements isolate a reusable linear-algebra calculation and the last numerical step. These do not justify an independent priority claim for rank–nullity, block repetition, or multiplying two inequalities. A registry contribution would document a checked part of the paper.

## Checks performed

1. Recomputed the cuts of the eight base wires and the four correction terms. In the base each transversal cuts two edges of size $q^2$ and two of size $q$. A correction cuts two edges of size $q^2$ per transversal. Simultaneous lower bounds use a product of nonzero minor polynomials over an infinite field. The example only needs that field hypothesis.
2. Checked the exact upper bound for the minimum. The two disjoint denominator products multiply to at least $n^6$, so one is at least $n^3$. Each numerator is at most $n^4$. This is the numerical step isolated in Lean.
3. Replayed the earlier Python file in a fresh runner and compared its output with the archive. Of 197 minimal factorizations, 53 had nonzero rank loss. In the $q=2$ example over $\mathbb F_{1009}$ the target rank was 4096, the designated pair ranks were 256, and the four transversal ranks were 128. Thus $\delta=1/16$ and all four local ratios are 4. The asymptotic conclusion comes from the general inequalities.
4. Checked the operator specialization. With $V=L\otimes F$ the two spectator sizes are $b$ and $e$, and the reshaped input has rank $fu$. The formal estimate becomes $b(fu-p)\le e(b\ell f-R)$. The correspondence between tensor flattenings and these operators is a written argument.
5. Distinguished the formal proof boundary, prior project dependencies and exact tests in the revised source. The paper does not assert that unrestricted exponent four has been proved.

## Search scope and limitations

The search used arXiv title, abstract and full-text retrieval, ordinary web searches, and targeted searches for related results on Hexagon, GitHub, Palomar and Prove2Me. Query families included “six-party Schmidt-rank cone”, “Rényi-0 rank inequalities”, “three against three tensor flattening ranks”, “fractional covers weighted graph cuts”, “six-party flattening ranks direct sums”, “causal decomposition tripartite unitary”, “commuting support algebras”, “invertible nonunitary causal decomposition” and “Lean Schmidt rank inequalities”. The cited papers were screened for matching hypotheses and conclusions. Related Lean search results about ordinary Schmidt decomposition and four-party rank questions did not establish an exact match.

There was no exhaustive MathSciNet or zbMATH classification search, private registry search, or independent referee review. Papers with unrelated terminology, unindexed manuscripts and equivalent results in a different formalism can be missed. Avoid “first”, “complete classification of all six-party ranks” and “Lean-verified proof of the conjecture” in all submission descriptions.
