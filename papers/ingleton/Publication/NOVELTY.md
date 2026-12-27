# Prior-art and claim review

**27 December 2026 · Four finite discrete random variables · PC-5403**

## Judgment

The proposed bound is worth focused external review. The strongest independently identifiable public upper certificate located here is 5/34. The proposed coefficient, approximately 0.146793059332051353, is smaller by 0.0002657641973604, about 0.181% of that bound. The arithmetic checks support that comparison. Whether the probabilistic proof is sound needs independent assessment. This search cannot certify worldwide priority.

The strongest priority risk comes from the comparison denominator itself. Let V be the violation in the paper, Q the joint entropy, m the input mutual information and J the sum of conditional input informations used in Theorem 1. The public review of #1438 already obtains

$$34V\le5\left(Q-m-\sum_i H(i\mid \text{the other three})\right).$$

By the chain rule the parenthesis is $J+I(A;B\mid CD)$. On the reduced laws in Section 2 the last term is zero, and the reduction preserves V and J for a positive violation. This gives the earlier coefficient on the same J. Credit the earlier refinement. Do not claim the subtraction of m alone as new. The proposed contribution is the **smaller universal coefficient**, together with the corrected column comparison and the transfer argument that retains the initial slack. Neither the scalar projection optimum nor the extremum of the four-block linear program equals a proved entropic optimum.

## Evidence checked

| Source | Relevant result and implication |
| --- | --- |
| [Dougherty, Freiling and Zeger](https://arxiv.org/abs/1104.3602) | Conditional copies and non-Shannon inequalities are prior methodology. |
| [Kaced](https://arxiv.org/abs/1302.2994) | Balancing and proof-technique context for the review's strengthening. |
| [Chang](https://arxiv.org/abs/2610.05168) | 19/124 from a four-step copy program. |
| [Mattioni #500](https://github.com/OpenRSI-Foundation/physics-commons/issues/500), [#885](https://github.com/OpenRSI-Foundation/physics-commons/issues/885) and [Wei #903](https://github.com/OpenRSI-Foundation/physics-commons/issues/903) | Successive certificates with coefficients 185/1212, 61/400 and 3/20. |
| [Abylkairov #1438](https://github.com/OpenRSI-Foundation/physics-commons/issues/1438) and [pinned source](https://github.com/sultan11th/pc5403-ingleton-5-34/tree/9d73197eafc1ca12649ac54664c4699439577c8d) | Explicit 5/34 upper certificate. Used for comparison, no claim to have rerun that external code. |
| [Zhang and Cui #1675](https://github.com/OpenRSI-Foundation/physics-commons/issues/1675) | Exact optimum in the four-block relaxation and the stronger balanced denominator. The most important overlap. |
| [AI Proof Watch chronology](https://aiproofwatch.com/problems/largest-normalized-ingleton-violation) | Secondary cross-check. Coverage of December entries can lag. |
| [Riis](https://sr123.github.io/conditional-parity-hashing/) and [Mergen's index](https://www.gokhanmergen.com/agentic-information-theory/papers/index.html) | Adjacent lower-bound, stability and group questions have different objectives. No outside lower-bound claim is needed for this article. |
| [Earlier public MathSlop archive](https://github.com/jacobalansussman/mathslop/tree/1ba177d61bde6b2b4751eed09ef8e0cfe66b70db/papers/ingleton) | HistoryProfiles, InputDependence and SharperDiscount already disclose the three-length projection, dependence transfer and final numerical coefficient. The new draft consolidates those notes. The finite-depth proof replaces the previous discounted average. |

## Search scope and remaining uncertainty

Searched arXiv full-text results, general web results and the Physics Commons issue index. Search strings included “normalized Ingleton violation”, “Ingleton score upper bound”, “PC-5403”, “5/34”, “0.14679”, the exact numerator, conditional mutual information and input dependence, plus domain-limited searches for matching material at Hexagon, Palomar, Prove2Me and GitHub. I examined issue texts and abstracts and followed the strongest numerical and denominator overlaps. No stronger independent coefficient or matching formal project surfaced. External indexing is incomplete. This does not establish the absence of a recent result, a differently normalized inequality or a platform entry. Check live platform indexes and late issue comments once more at submission.

## Review order

1. Verify preservation of V, J and the simultaneous binning limit. Zero entropy and nonpositive V are separate cases.
2. Check path readings and every mark permutation, particularly the two local exchanges using only restricted marginals. Confirm conditional samples exist simultaneously before taking limits.
3. Recheck the retirement identity and both interval comparisons. The earlier NineColumns and Ledger combined transition omitted a positive term. Use the corrected proof in this article.
4. Audit the observation inequality with finite errors and the transfer cost of five times m. Confirm records can be reattached and symmetrized with the claimed entropy changes.
5. Compare the two exact expansions, the formal hypotheses and the theorem statement. A successful scalar proof would still leave all steps connecting an arbitrary joint law to these hypotheses.

## Suggested public wording

“We give an explicit recursive certificate for a proposed universal upper bound on the normalized Ingleton violation, improving the coefficient 5/34 to 0.146793059332051353. The paper includes a correction to an earlier history argument. The exact supremum remains open.”

Avoid “first”, “record”, “fully verified”, or “solved PC-5403” without additional evidence.
