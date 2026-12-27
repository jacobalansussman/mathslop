# Column inequalities and a recursive bound for Ingleton certificates

This is the candidate Lean project for the scalar part of the Ingleton paper. The probability problem asks how large a violation of a four-variable entropy inequality can be relative to the joint entropy. This project treats two parts of a proposed upper bound. It leaves a substantial argument between them.

## What the declarations say

All compared declarations live in `Ingleton`. The imported library is Std. The proposed comparison allows only `propext`, `Classical.choice` and `Quot.sound`.

- `history6`, `history7` and `history9` project selected explicit linear inequalities for lengths 6, 7 and 9. Write a history as four scalars and eleven arrays indexed from one. Lowercase p, l, r, j, u, v represent P, L, R, J, U, V of the local history. Epsilon, theta, a and b are the four shared scalars. The arrays need only satisfy the displayed 39, 49 or 69 inequalities respectively. They need not arise from random variables. Each conclusion has the form $u_1 a+u_3 \theta \le u_0 \varepsilon+u_2 b$. In order, the tuples $(u_0,u_1,u_2,u_3)$ are (1700,34,62,248), (28014,462,690,3990) and (8116320,101910,120330,1010730).
- `step` says that transfer of the six scalar coordinates, including a deduction of five times the common input dependence, makes incoming potential at least the preceding outgoing potential. Stage.u is R in the manuscript and Stage.s is S.
- `escape` says that starting at a nonnegative value, a one-step increase with positive deficit d forces the value at every index j to be at least j copies of d.
- `remainder` assumes transfer for every adjacent pair, PairBound for the initial experiment paired with every successor, and a common upper bound on incoming potential. It also assumes that sufficiently many copies of every positive scalar exceed every fixed scalar. It deduces $D_* V + \mathrm{loss} \le N_* (Q-m)$. The two-stage inequality is the paper's expanded identity with the nonnegative second-stage slack discarded. The first-stage slack can be retained.
- `closure` drops a nonnegative loss and reduces the fraction by cross multiplication. No positivity or division by a denominator is tacitly required. `comparison` compares the resulting rational coefficient to 5/34 over natural numbers by exact cross multiplication.

The two helper lemmas add and scale nonnegative quantities. They are implementation details. The row hypotheses are entered directly in the challenge. Their order follows [weights.json](https://github.com/jacobalansussman/mathslop/tree/1ba177d61bde6b2b4751eed09ef8e0cfe66b70db/papers/ingleton/HistoryProfiles/weights.json). Each proof combines the indicated multiples in an addition tree before using ordered-ring normalization.

## Limits and provenance

The [history paper](https://github.com/jacobalansussman/mathslop/tree/1ba177d61bde6b2b4751eed09ef8e0cfe66b70db/papers/ingleton/HistoryProfiles) supplies the projected rows. [Dependent inputs](https://github.com/jacobalansussman/mathslop/tree/1ba177d61bde6b2b4751eed09ef8e0cfe66b70db/papers/ingleton/InputDependence) motivates the transfer and [Sharper discount](https://github.com/jacobalansussman/mathslop/tree/1ba177d61bde6b2b4751eed09ef8e0cfe66b70db/papers/ingleton/SharperDiscount) supplies the constants. The finite-depth proof adapts the latter's limiting argument. No prior matching Lean formalization was identified in the searches described in the accompanying review. Novelty is uncertain. The older binary-tree work in volume 01 concerns other scalar inequalities and supplied the ordered-ring idiom.

No formal theorem here proves that an arbitrary law admits these histories, or that their projections imply PairBound. The archive gives a separate check of the integer expansions and a written argument for the probabilistic assumptions. The exact optimum, sharpness witnesses, and arbitrary-length interpolation are outside the claims. A zero-entropy law causes no division in the proposed theorem. All users of these results must establish the listed hypotheses.

Jacob A. Sussman directed the research. OpenAI ChatGPT contributed substantially to the mathematics, formalization, generated combinations, code and drafting. No independent review or successful Lean or Comparator build is asserted in this snapshot. The suggested repository licence for a standalone submission is Apache-2.0, subject to the human contributor's approval. This draft confers no new licence on MathSlop.

## Reproduction

Run `sh check.sh` in this directory, then `sh check.sh --comparator` in an environment with the Comparator sandbox. Challenge.lean is deliberately incomplete. Solution.lean must compile independently without placeholders. The audit includes the helpers as well as compared declarations. Require the printed dependency sets to be subsets of the three permitted axioms. Retain logs with the exact source revision. The registry independently rechecks the approved snapshot.
