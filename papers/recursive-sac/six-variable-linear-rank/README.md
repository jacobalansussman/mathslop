# Recursive SAC in the six-variable rank problem

**27 December 2026 · Method transfer and its limits**

[Method paper](../../six-variable-linear-rank/sac/Recursive-SAC-Rank.pdf) · [Six-variable application](../../six-variable-linear-rank/sac/Six-Ordered-Maps.pdf) · [LaTeX, exact checks and certificates](../../six-variable-linear-rank/sac/)

The useful instruction from the [arithmetic triangle calculation](../) was to retain the maps at the open ends of a path. In a subspace arrangement the analogue is the map induced on cohomology by a sequence of quotient projections. We use ordinary finite-dimensional vector spaces throughout. The argument requires no arithmetic comparison theorem, and it supplies no verification of the arithmetic claims.

## What carries over

**Track the correction at each step.** For disjoint blocks and a contraction, the vertices of the complex are the quotients by the corresponding sums. Deleting and merging blocks give long exact sequences. Complementary contraction in the dual arrangement reverses cohomological degrees with a shift of two. One can recursively produce new arrangements from the projected cochains modulo boundaries by adjoining cohomology itself as a label. If $f_i$ is the kernel dimension on cochains, $q_{i-1}$ the preceding differential image on that kernel, and $\lambda_{i-1}$ the preceding cokernel dimension on cohomology, the new rank is

$$y_i=f_i-q_{i-1}-\lambda_{i-1}.$$

Three independent coordinate lines and contraction by the plane with coordinate sum zero already force a correction of one.

**Retain ordered composites.** For projections along $A\subseteq B\subseteq C\subseteq D$, let $\rho$ record their induced ranks in a fixed degree. The two images inside the space at $C$ are nested. Intersecting both with the kernel towards $D$ yields

$$\rho(B,C)+\rho(A,D)\ge \rho(A,C)+\rho(B,D).$$

This is the chain-supermodularity inequality for rank invariants. Equality of the two middle vertices gives Sylvester's rank inequality. Each of two explicit 13-term proofs needs only one such composition term. The same inequalities fail by one on a cyclic table admitted by all the preceding tests. With duals and permutations the difference covers 2,880 labeled facets. One representative also has a proof from two simultaneous intersections. The advance is the exact separation between stated tests. We make no claim that the individual facets are new or that recursive SAC is necessary for every proof.

## Where paths stop being enough

A second recursion strips off the first and last vertices of a diagram. Given bottom $0$, top $1$ and comparable interior vertices $x,y$, replace the proposed ranks by

$$R(x,y)=r(x,y)-r(0,y)-r(x,1)+r(0,1).$$

This is the rank on the kernel towards the top modulo its intersection with the image from the bottom. Conversely, add coordinate projections, inclusions and a constant summand to recover the initial ranks. Theorem 6.1 gives the exact equivalence for admissible integral ranks.

With at most three free labels the remaining interior has no two composable strict arrows. Every admissible assignment is realizable as an abstract diagram over every field. With four free labels, two incoming lines in a plane may be forced to coincide by one outgoing map and to differ by another. All path checks can still pass. Section 6 of the application exhibits the obstruction inside an actual numerical lift. A binary matrix realizes the same observed table.

**Consequence for further recursion.** Compare incoming images against more than one outgoing kernel at a time. Then check whether the obstruction applies to every lift of the observed data. The binary example shows why both steps matter. The present calculation has no realization theorem across all diagrams, and the unrestricted six-variable polyhedrality question remains unresolved.

## Compatibility between diagrams · 27 December 2026

[Full proof in AMS-LaTeX](../../six-variable-linear-rank/branches/Branch-Compatibility.tex) · [Exact checker and data](../../six-variable-linear-rank/branches/check.js) · [Review bundle](../../six-variable-linear-rank/branches/Branch-Compatibility-review.zip)

**A shared list of dimensions is insufficient.** Even assigning every comparable map rank and realizing each entire contraction diagram separately can leave an impossible table. This persists with the same 278 numbers used throughout, after checking 20,987 numerical conditions. The witness works with maps over any field. The common numerical data alone lose the relative positions of subspaces belonging to different diagrams.

**What recovered the missing condition.** Contract E in the dual arrangement, take the intersection of the images of F and C once, and use that same intersection for every subsequent quotient. Applying Ingleton there and adding eleven map or subspace inequalities cancels all the hidden coordinates. The resulting six-label inequality cuts off the witness by one unit and supports a facet. With the dual and permutations this gives two orbits of 720. A second construction quotients by both alternating triple intersections at once in the cyclic section.

**What remains.** Even testing every exact symmetry average can miss these asymmetric facets. A finite decision procedure would need a reason that some bounded collection of shared quotient constructions suffices, or an independent description of the cone. Failure at a given level does not prove that the hierarchy continues indefinitely.

## Exactness on the cyclic section

[Compiled manuscript](../../six-variable-linear-rank/branches/Branch-Compatibility.pdf) · [Exact enumeration](../../six-variable-linear-rank/branches/)

A shared quotient closes the remaining gap for the cyclic section. Intersect the three alternating spaces on each side, sum the two intersections, and quotient every label by that same sum. Each mixed subset then loses precisely the dimension of the sum. The resulting correction gives four cuts under reflection and duality. Each can fail when the other three hold. With the ordered tests for the table and its dual, these four cuts are sufficient on the cyclic section. Exact double description and finite-field realizations give 169 facets and 157 extreme rays there. The proof of sufficiency uses the finite list of constructions. No unrestricted bound on the required quotient operations follows.

## Coupling all cycle tests · 27 December 2026

[Cycle-Tests.pdf](../../six-variable-linear-rank/sparse-graphs/Cycle-Tests.pdf) · [Sparse-Six.pdf](../../six-variable-linear-rank/sparse-graphs/Sparse-Six.pdf) · [Source and replay](../../six-variable-linear-rank/sparse-graphs/)

A transport may be reused on many branches. To test whether all the branches force $MT=T^2M$, impose the marked cycle relations in one group, omitting the scalar signs. If the word $MTM^{-1}T^{-2}$ survives in a finite quotient, tensor **every edge simultaneously** with the corresponding permutation matrix from the regular action. This preserves every marked cycle defect after normalization and makes the relative error in doubling at least one half. It need not preserve ranks of more general block matrices.

For at most eight labels, including the axes, the enumeration shows that the unsigned groups are residually finite and only the identity is conjugate to its square. Thus if the doubling word vanishes, a finite product of conjugates of the relators controls the rank distance of $T$ from a scalar sign. Doubling then controls its distance from the identity. The nine-label construction reaches the threshold for this particular forcing problem. This does not bound the number of labels required by other mechanisms.

For a complementary positive result on six labels, the sparse graph paper compares the projected spaces of each label on disjoint sets of axes. Their joint dimension defect controls the cost of splitting the label, while the individual deficits control simultaneous repairs to isomorphisms. The bound is uniform in the field and dimension, so the resulting polyhedral descriptions extend to the corresponding exposed faces of the closed cone.

**Correction.** Keep the ranks after retaining two rows and all columns or two columns and all rows. The first sparse graph draft omitted two of these. Its projection identifies three distinct extreme rays. The revised computation checks all 63 observations for each of the 49 extreme rays in the one-zero-block case.
