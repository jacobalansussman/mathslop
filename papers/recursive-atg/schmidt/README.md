# The six-party Schmidt-rank problem

[Collected PDF](Schmidt-ranks.pdf) · [Complete LaTeX source](Schmidt-ranks-source.zip) · [Build instructions](BUILD.md) · [All recursive ATG notes](../)

**The unrestricted exponent-four inequality remains open in these drafts.** The first three pages of the collection give the question, a sharpness example, a guide to the results and a linked table of contents.

For a nonzero tensor on six finite-dimensional sites, let $r_S$ be the rank of the flattening across $S$ and its complement. The question is whether every such tensor satisfies

$$
r_{ABC}^4 \le r_{AD} r_{BC} r_{EF} r_{ABE} r_{ABF} r_{ACE} r_{ACF}.
$$

### Note 56 · Intermediate spaces and equality cases

[Routes.pdf](Routes.pdf) · [Routes.tex](Routes.tex) · [Review ZIP](../Routes-checks.zip) · [Exact checks](../../recursive-sac/schmidt/routes/)

For an invertible target in dimensions $(s,n,n,s,n,n)$, one of the four triple ranks equaling $s$ suffices. If all four equal $s$, separate changes of basis give five independent wires. For the general problem one may assume $r_{IJ}=sn$ when $I$ is $A$ or $D$ and $J$ is $B,C,E$ or $F$. The rank $r_{AD}$ is still free. Section 6 shows why four local comparisons alone can fail even close to equality.

### Note 55 · After the collected edition

[Returns.pdf](Returns.pdf) · [Returns.tex](Returns.tex) · [Review ZIP](../Returns-checks.zip) · [Recursive SAC methods and tests](../../recursive-sac/schmidt/)

The pair symmetry reduction applies over every field. Theorem 9 disproves a proposed bound on overlap, even after the flags are recomputed on tensor powers. The 196-page collection above retains Notes 30–54.

### Where to start

- [Note 31](Three-by-three.pdf) connects this inequality to the proposed description of the six-party log-rank cone. [Note 32](Overlap.pdf) gives the general exponent 3.442269 using the Euclidean pricing theorem.
- [Note 34](Invertible.pdf) explains how to reduce to invertible targets. [Note 37](Flags.pdf) defines the two filtrations. The later [Note 52](Swaps.pdf) disproves the proposed geometric-mean bound (G). Its examples satisfy both (F) and the original inequality (H).
- [Note 53](Pairs.pdf) proves the square-root bound for certain equivariant sums. [Note 54](Singlets.pdf) proves (H) for certain qubit operators with a nonzero symmetric singlet contraction. The finite permutation symmetry in Note 34 does not imply the assumptions in Note 54.

### Papers and checks

All 25 papers below use the same typesetting as the collection. Each source file builds independently with [schmidtnotes.sty](schmidtnotes.sty). The check archives for Notes 30–46 preserve the earlier editions. The archives for Notes 47–54 contain the revised source and the original computational material.

| Note | Paper | LaTeX | Checks |
| ---: | --- | --- | --- |
| 30 | [Pair cuts and fractional covers of tensor ranks](Pair-cuts.pdf) | [Pair-cuts.tex](Pair-cuts.tex) | [ZIP](../Pair-cuts-checks.zip) |
| 31 | [Three against three in the Schmidt-rank cone](Three-by-three.pdf) | [Three-by-three.tex](Three-by-three.tex) | [ZIP](../Three-by-three-checks.zip) |
| 32 | [Overlapping projections and the six-party Schmidt-rank cone](Overlap.pdf) | [Overlap.tex](Overlap.tex) | [ZIP](../Overlap-checks.zip) |
| 33 | [The cubic Fourier coefficient in the six-party Schmidt-rank problem](Cubic.pdf) | [Cubic.tex](Cubic.tex) | [ZIP](../Cubic-checks.zip) |
| 34 | [Invertible witnesses for tensor rank inequalities](Invertible.pdf) | [Invertible.tex](Invertible.tex) | [ZIP](../Invertible-checks.zip) |
| 35 | [Compatible projections in the six-party rank problem](Compatible.pdf) | [Compatible.tex](Compatible.tex) | [ZIP](../Compatible-checks.zip) |
| 36 | [A seven-term flattening inequality at small target rank](Layers.pdf) | [Layers.tex](Layers.tex) | [ZIP](../Layers-checks.zip) |
| 37 | [Two filtrations of one invertible tensor](Flags.pdf) | [Flags.tex](Flags.tex) | [ZIP](../Flags-checks.zip) |
| 38 | [Lifting two filtrations through a shared tensor factor](Bridge.pdf) | [Bridge.tex](Bridge.tex) | [ZIP](../Bridge-checks.zip) |
| 39 | [A six-party rank inequality with two distinguished qubits](TwoCuts.pdf) | [TwoCuts.tex](TwoCuts.tex) | [ZIP](../TwoCuts-checks.zip) |
| 40 | [Shared subspaces and a six-party rank inequality](SharedPlanes.pdf) | [SharedPlanes.tex](SharedPlanes.tex) | [ZIP](../SharedPlanes-checks.zip) |
| 41 | [Rigidity and compatibility of nested tensor restrictions](NestedCuts.pdf) | [NestedCuts.tex](NestedCuts.tex) | [ZIP](../NestedCuts-checks.zip) |
| 42 | [Quantitative compatibility for nested tensor restrictions](AccessibleSpace.pdf) | [AccessibleSpace.tex](AccessibleSpace.tex) | [ZIP](../AccessibleSpace-checks.zip) |
| 43 | [A sharp rank bound for nested tensor restrictions](RankBudget.pdf) | [RankBudget.tex](RankBudget.tex) | [ZIP](../RankBudget-checks.zip) |
| 44 | [Overlapping restrictions and a six-party rank inequality in dimension seven](Seven.pdf) | [Seven.tex](Seven.tex) | [ZIP](../Seven-checks.zip) |
| 45 | [Shared linear observations and a dimension-eight rank obstruction](Joint.pdf) | [Joint.tex](Joint.tex) | [ZIP](../Joint-checks.zip) |
| 46 | [Common lifts and a six-party rank inequality in dimension eight](Lifts.pdf) | [Lifts.tex](Lifts.tex) | [ZIP](../Lifts-checks.zip) |
| 47 | [Residual slices and symmetry in the six-party Schmidt-rank problem](Residuals.pdf) | [Residuals.tex](Residuals.tex) | [ZIP](../Residuals-checks.zip) |
| 48 | [Two kernels and a six-party Schmidt-rank inequality in dimension nine](Kernels.pdf) | [Kernels.tex](Kernels.tex) | [ZIP](../Kernels-checks.zip) |
| 49 | [Evaluating two restrictions of a tensor and the six-party rank inequality in dimension nine](Evaluation.pdf) | [Evaluation.tex](Evaluation.tex) | [ZIP](../Evaluation-checks.zip) |
| 50 | [Moving quotients of two tensor restrictions](Moving.pdf) | [Moving.tex](Moving.tex) | [ZIP](../Moving-checks.zip) |
| 51 | [Moving subspaces and the rank of a target flattening](Shared.pdf) | [Shared.tex](Shared.tex) | [ZIP](../Shared-checks.zip) |
| 52 | [Failure of the geometric-mean bound for two tensor filtrations](Swaps.pdf) | [Swaps.tex](Swaps.tex) | [ZIP](../Swaps-checks.zip) |
| 53 | [Two overlapping operators and the square-root bound for tensor filtrations](Pairs.pdf) | [Pairs.tex](Pairs.tex) | [ZIP](../Pairs-checks.zip) |
| 54 | [Singlet contraction and a six-party Schmidt-rank inequality](Singlets.pdf) | [Singlets.tex](Singlets.tex) | [ZIP](../Singlets-checks.zip) |

### Editorial record

The 27 December 2026 edition collects Notes 30–54 from [the earlier revision](https://github.com/jacobalansussman/mathslop/tree/147a09b5360decc2d5c9b82d165a8b94a423f752/papers/recursive-atg). It adds a guide, harmonizes notation in the guide and standardizes layout, navigation and cross-references. The individual papers retain local numbering, dates and mathematical scope. Earlier papers describe some questions that later papers answer.

These are AI-assisted research drafts. The editorial checks cover typesetting, internal PDF links, compilation and preservation of the supplied computational files. They do not certify the proofs or establish priority.
