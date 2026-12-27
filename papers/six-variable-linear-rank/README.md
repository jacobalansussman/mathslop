# Six-variable linear rank cone

**Open problem.** Let H(S) be the dimension of the sum of six labeled subspaces indexed by S. Does the closed conic hull of the 63 nonempty ranks, over all fields, admit a finite list of defining inequalities?

These are AI-assisted research drafts. No complete decision on polyhedrality is claimed. The proofs and priority of individual results are open to review.

## Sparse graphs and cycle tests · 27 December 2026

[Sparse graphs (PDF)](sparse-graphs/Sparse-Six.pdf) · [Cycle tests (PDF)](sparse-graphs/Cycle-Tests.pdf) · [AMS-LaTeX and exact checks](sparse-graphs/) · [Review bundle](sparse-graphs/Sparse-graphs-review.zip)

Every fixed pattern of independent spanning axes and graph components with disjoint supports within a label and invertible nonzero blocks gives an exposed rational polyhedral face on six labels. The three-by-three case with one missing block has **21 facets and 49 rays in dimension nine**. The first version dropped two rectangular ranks. Its 30 facets and 36 rays apply to the seven-dimensional projection. The corrected paper and checker cover all 63 subset ranks. The second paper gives a sharp nine-label threshold for forcing nontrivial doubling by induced cycle tests in this model, counting the axes. More general block ranks and subspaces without spanning axes remain outside the argument.

## Complete cyclic section · 27 December 2026

[Full paper (PDF)](branches/Branch-Compatibility.pdf) · [LaTeX source](branches/Branch-Compatibility.tex) · [Facet and ray data](branches/finalcone.json) · [Review bundle](branches/Branch-Compatibility-review.zip)

The section fixed by rotation through one place has dimension 13, with **169 facets and 157 extreme rays**. Of those rays, 86 distinguish the orientation of the cycle. The ordered tests for the table and its dual become exact in this section after adding four individually necessary inequalities obtained by a common quotient. [The paper and the exact enumeration](branches/) give both inclusions. This completes the cyclic classification. Polyhedrality in 63 coordinates remains open.

## Compatibility between branches · 27 December 2026

[Proof summary (PDF)](branches/Branch-Summary.pdf) · [AMS-LaTeX paper](branches/Branch-Compatibility.tex) · [Exact checker](branches/check.js) · [Review bundle](branches/Branch-Compatibility-review.zip) · [Results and scope](branches/)

One coherent assignment of dimensions admits all the individual diagrams of contraction ranks, yet fails a necessary common-quotient inequality. Two orbits of 720 facets witness this obstruction. The failure survives imposing the exact average under every nontrivial permutation subgroup simultaneously. The manuscript also proves a cyclic inequality and the extremality of two cyclic tables in ambient dimensions 18 and 27. The full polyhedrality question remains open.

## Ordered quotient maps · 27 December 2026

[Six-variable results](sac/Six-Ordered-Maps.pdf) · [Recursive SAC method](sac/Recursive-SAC-Rank.pdf) · [LaTeX and exact checks](sac/) · [Review bundle](sac/Six-SAC-review.zip)

Retaining the ranks of compositions recovers four orbits of 720 labeled facets missed by the preceding test. One composition term suffices in each of two 13-term proofs. The new calculation also identifies when individual diagrams can be realized and exhibits an impossible assignment above a genuine binary rank table. The full polyhedrality question remains open.

## Papers of 26 December 2026

| Question | Draft | Reproduction |
| --- | --- | --- |
| How does sharing the first intersection change a two-step test? | [When two intersection tests must agree](archive/Six-ranks.pdf) | [Checks](archive/Six-ranks-checks.zip) |
| Which rank tables occur on two symmetry slices? | [Two exact symmetry slices](archive/Six-subspace-slices.pdf) | [Checks](archive/Six-subspace-checks.zip) |
| What can be repaired with controlled rank loss? | [Repairing a facet](archive/Six-rank-retraction.pdf) | [Checks](archive/Six-rank-checks.zip) |
| How do overlapping conditional independences interact? | [Overlapping equalities](archive/Six-rank-flags.pdf) | [Checks](archive/Six-rank-flags-checks.zip) |
| How much common data do two triples need? | [Gluing two triples of subspaces](archive/Six-rank-gluing.pdf) | [Checks](archive/Six-rank-gluing-checks.zip) |
| Which operator graph constructions are polyhedral? | [Block ranks and six subspaces](archive/Six-rank-blocks.pdf) | [Checks](archive/Six-rank-blocks-checks.zip) |
| What survives projection of the unrestricted cone? | [An exact projection](archive/Six-rank-polygon.pdf) | [Checks](archive/Six-rank-polygon-checks.zip) |

Start with the gluing theorem for the reduction to shared profiles. At most five extreme profiles suffice for each extreme ray with positive shared dimension, allowing limiting profiles. The open issue is uniform finiteness across rays. The polygon paper gives a rank-79 ray forcing dimension 65 in every nonzero integral profile at two cuts. Its exact two-dimensional projection does not determine the other coordinates in general.

The original [project selection memo](archive/Recursive-ATG-top-10.md) and [screening script](archive/ATG-screening-checks.py) explain the starting question. The memo records the search as it stood on 26 December. For archive integrity see [SHA-256 hashes](archive/SHA256SUMS). Each checks archive includes its own instructions.
