# Checks and priority review for the noisy W bound

27 December 2026

## Claim to submit

A computer-assisted upper bound strictly below 0.6164934 for the unrestricted classical triangle with uniform noise, plus a total variation margin at 0.6165 and necessary equality constraints on the displayed certificate class. The certificate imposes neither response symmetry nor an alphabet bound. The construction at 0.60632429357911… is credited to prior work. The status of 0.61 remains undecided.

## Comparison

| Work | Overlap and distinction |
|---|---|
| [Wolfe, Spekkens and Fritz](https://arxiv.org/abs/1609.00672), [Navascués and Wolfe](https://arxiv.org/abs/1707.06476) | Inflation and its completeness in the limit precede this paper. The new certificate uses a fixed three-copy sample. |
| [Razborov](https://doi.org/10.2178/jsl/1203350785), [Gunderson, Poderini and Bravo-Hermsdorff, QPL 2025](https://qpl2025.github.io/accepted/) and [TQC 2026](https://tqc.iaqi.org/2026/accepted-posters/index.html) | The joint product of two extensions over a labeled common part is a standard source of squares. Applying flag algebras to causal inequalities has already been announced. The TQC abstract does not specify a numerical bound on this line. I could not check results beyond the accessible abstract and program. |
| [Wolfe et al.](https://arxiv.org/abs/1909.10519) | Positive semidefinite conditions in quantum inflation have important precedents. The classical test here uses a joint assignment to all 27 entries. |
| [da Silva, Pozas-Kerstjens and Parisio](https://arxiv.org/abs/2503.16654) | Explicit local constructions and Bell inequalities for the same small network. Distinguish the uniform-noise line from restricted response models and other symmetry slices. |
| [Don et al. v3](https://arxiv.org/abs/2605.00981v3) | Direct comparator. Appendix A excludes 62207/100000 with a three-copy integer inflation calculation. Appendix B gives descent. The new exclusion uses 3082467/5000000. The paper does not claim to originate either descent or symmetry reduction. |
| [Eve and Nowicki](https://doi.org/10.5281/zenodo.24595394), [readable text](https://maciejnowicki-hyperintelligence-eve.com/read/24595394/full.txt) | Pages 8–10 supply the quintic lower construction. The quantum attainability and results for restricted binary classical feeds in the deposit concern different bounds from unrestricted classical incompatibility. |

Combining the exclusion with the cited quantum realization and descent gives the interval [0.6164934, 0.6245]. Its length is 0.0080066. This compares with 0.00243 using the two Don et al. endpoints alone. The quantum upper endpoint in this comparison is chosen for convenience, without a claim of optimality.

## Search record and limitations

Searched public web indexes, arXiv titles and full-text results, journal records, indexed Zenodo, Hexagon and GitHub pages, plus QPL and TQC programs. Search families included the exact constants 0.6164934, 0.6165, 0.606324293 and 0.622070, variants of noisy W and binary triangle with classical compatibility, visibility and inflation, and conditional iid matrices, positive semidefinite constraints, flag algebras, causal subgraph inequalities and the names of the relevant authors. Followed the most pertinent matches to their primary texts or program records. The search did not identify an equal or stronger unrestricted upper bound in the accessible material. It does not exclude unindexed work, a differently parameterized theorem or results behind conference abstracts.

**Recommended claim**  
The supplied three-copy certificate improves the specific upper exclusion reported by Don et al. The two structural claims concern equality within this class of scores. Avoid any assertion of a first use of flag products, a first use of semidefinite constraints, a uniquely necessary method, an absolute priority result, or an exact threshold.

## Verification boundary

[Original integers](https://github.com/jacobalansussman/mathslop/tree/14692e8743291072d57735ba9972f2edbadf6679/papers/binary-triangle/noisy-w) · [Remote verification](https://github.com/jacobalansussman/mathslop/actions/runs/52142495318) · [Compared statements](palomar/Challenge.lean) · [Proofs](palomar/Solution.lean)

The kernel-checked implication requires the joint-law identities and a uniformly negative score. The paper derives the identities from the classical source model. The C++, Python and compiled Lean programs provide the finite arithmetic check. The C++ checker also rejects the control with Gram blocks removed. For the tighter visibility all three report −4683547964560752. No proof checker has certified the whole chain from an unrestricted source model to the final decimal. No independent human review has been represented as complete.
