# The normalized Ingleton violation

Which finite joint laws make the Ingleton inequality fail by the greatest fraction of joint entropy?

$$
M=\sup_{H(ABCD)>0}\frac{I(A;B)-I(A;B\mid C)-I(A;B\mid D)-I(C;D)}{H(ABCD)}.
$$

**Correction, 27 December.** The [replacement proof and certificates](HistoryProfiles/) correct a missing term in the archived history argument. Use that proof for every application of the nine-column bound, including the recursive upper bound. The old combined transition is withdrawn.

**The exact value remains open in this work.** The current drafts give

$$
0.11168443305 < M \le \frac{30692449667663623017577378043}{209086518172743861009326103218}
<0.146793059332051353.
$$

These are AI-assisted research drafts for review. The original archival PDFs retain their drafting labels, including “private” on earlier copies. They are released here by authorization. Earlier bounds in the historical material are superseded by the current pair. No priority or peer review is claimed.

## Start here

| Paper | Result | Source |
| --- | --- | --- |
| [Sharper discount](SharperDiscount/SharperDiscount.pdf) | **Current upper bound.** Exact improvement with a discount of $16/3539$, retaining the subtraction of input dependence. | [TeX](SharperDiscount/SharperDiscount.tex) |
| [Dependent inputs](InputDependence/InputDependence.pdf) | Subtracts the full input mutual information from the earlier denominator. | [TeX](InputDependence/InputDependence.tex) |
| [Deleting shifts](ShiftDeletion/ShiftDeletion.pdf) | Equivalent counting criterion for the unrestricted problem and a sharp deletion penalty at the current upper coefficient. | [TeX](ShiftDeletion/ShiftDeletion.tex) |
| [Column comparisons](HistoryProfiles/HistoryProfiles.pdf) | Corrected retirement step, three lengths of history and sharp scalar envelopes. | [TeX](HistoryProfiles/HistoryProfiles.tex) |
| [Closing a path of probability kernels](../recursive-sac/ingleton/ClosingPaths.pdf) | A trace test for the residual information. | [TeX](../recursive-sac/ingleton/ClosingPaths.tex) |
| [Overlapping conditional copies](SixCycle/SixCycle.pdf) | Cuts off the full old optimum at 5/34. Classifies all 64 overlap choices in one fixed three-table relaxation. Exactly the 16 sharing both endpoints improve its optimum. | [TeX](SixCycle/SixCycle.tex) |
| [Recursive bound](RecursiveBound/RecursiveBound.pdf) | Use with the [corrected history argument](ColumnLoss/). A record survives a change of experiment. A discounted sum carries the resulting inequality through arbitrarily many stages. | [TeX](RecursiveBound/RecursiveBound.tex) |
| [Lattice switches](LatticeSwitches/LatticeSwitches.pdf) | Constructive lower bound via an average argument and finite-law approximation. | [TeX](LatticeSwitches/LatticeSwitches.tex) |
| [Stability trees](StabilityTrees/StabilityTrees.pdf) | Stability inequalities with explicit arithmetic checks. | [TeX](StabilityTrees/StabilityTrees.tex) |
| [Output entropy](OutputEntropy/OutputEntropy.pdf) | Refinements with a penalty for one output. | [TeX](OutputEntropy/OutputEntropy.tex) |

The optimum of a relaxation need not be realized by a distribution. The numerical gap is about 0.035109. For the latest numerical bounds, read [Sharper discount](SharperDiscount/) and [Lattice switches](LatticeSwitches/). The [dependent-input argument](InputDependence/) is used in the new certificate. The [deletion criterion](ShiftDeletion/) leaves the critical exponent open. The [initial correction](ColumnLoss/) recovers the earlier nine-column bound separately.

## Reproduce the calculations

With a checkout of this directory, run `python3 -I verify.py`. It checks [SHA-256 digests](SHA256SUMS), extracts the [volumes](archives/) together in a temporary directory, compares the featured manuscripts and invokes the corrected comparisons, dependent-input expansion, finite counting tests and main arithmetic replay. The historical checks are retained for reproducibility. Their input rows require the correction above. Use Python 3.10 or later. Independent verification of the sampling, convergence, analytic inequalities and reductions still requires reading the proofs. The replay does not invoke a proof assistant or run every historical experiment.

For manual inspection extract all volumes into a **single new directory**. Each is a standard ZIP. The first seven numbered groups together reproduce the 328-file main review set byte for byte. Later groups restore earlier work, retaining nested dependencies where an original script uses relative paths.

| Volumes | Contents |
| --- | --- |
| 01 | Five main articles, comparison witnesses, table certificates, tree calculations and replay entry point |
| 02–03 | Conditional copies, return paths, observation inequalities, nine-column history, feedback, coupling and discounting |
| 04a–04b | Lattices, switches, coding, orbits, masks and random constructions |
| 05–07 | Channels, recoupling, relaxation counterexamples, structural results and small-budget estimates |
| 08a–08b | Early bounds, one-sided alphabets, packing and four-step tests |
| 09 | Gaussian vector laws, one-alphabet approximation and necessary growth conditions |
| 10 | Lattice limits, split kernels, projection and sampling |
| 11a–12 | Posterior experiments, initial endpoint constraints and supporting certificates |

The historical groups contain restricted results, failed approaches and intermediate bounds. A local statement in them should be read with the hypotheses of its own manuscript.
