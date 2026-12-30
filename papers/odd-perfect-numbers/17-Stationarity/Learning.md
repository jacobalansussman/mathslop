# Can a learned rule generate the next inverse?

Jacob Sussman · Computational experiments for independent review · 30 December 2026

## 1. A two-level experiment on the proof

The [middle-step proof](Intermediate.md) needs a polynomial $R$ of degree less than $c$ satisfying
$$
             G_{c+1}(z)^n R(z)\equiv1\pmod{z^c}.
$$
The arithmetic proof suggested this experiment. The code tests whether the rule could be recovered from examples **after** the mathematical solution was known. The task, recurrence family and validation test were supplied. The implementation contains no table of answers or binomial formula for its predictions.

[The search](lift_search.py) first computes six local inverses by coefficient comparison at $c=12$ and $n=2,3,4,5,6,8$. For each it looks for primitive integer coefficients satisfying
$$
                (a i+b)r_{i+1}=(d i+e)r_i,\qquad r_0=1 .
$$
It tests $|a|,|d|\le8$, $1\le b\le8$, determines $e$ from the first step and rejects ambiguous fits. A second search uses the learned tuples themselves as examples. For each entry it tries constant, affine and quadratic functions of $n$ in that order, with integer coefficients between $-4$ and $4$. Its output generates a fresh rule for each depth,
$$
             (a,b,d,e)=(1,1,1,-n).
$$
This gives $r_i=(-1)^i\binom ni$ by induction, including the zero tail. The algebraic verification for arbitrary depth is just $G_{c+1}(z)(1-z)=1-z^{c+1}$. Each finite prediction is separately checked by multiplication modulo $z^c$.

| Prediction on 290 unseen pairs | Accepted |
|---|---:|
| Try all six training rules unchanged | 0 |
| Generate a rule from the fitted functions | 290 |
| Direct coefficient comparison, the general fallback | 290 |
| Reuse the generated rule after changing the base polynomial | 0 |

The held-out depths were $1,7,9,\ldots,64$ (all integers from 9 through 64) crossed with $c=8,14,24,40,68$. For the negative controls the coefficient of $z^2$ was increased by one before raising the polynomial to the specified power. The general fallback solved every altered input. The frozen baseline is intentionally weak since $r_1$ already depends on $n$. The useful result is a compact generator of exact inverses within a chosen grammar. This does not measure autonomous discovery, open-ended self-improvement, or speed relative to a hand-coded binomial formula.

See [learned parameters](lifts.json). The inverse test in [run.py](run.py) separately checks 2,304 evaluations of the complementary polynomial and 180 rational polynomial coprimality cases.

## 2. Searching for bounds with exact certificates

[The elimination program](learn.py) works with the leading-order inequalities of [Sections 3, 5 and 7](Fermat.md), normalizing $W=1$ and writing $j=\log J/W$ and $q=\log Q/W$. The other size variables are also divided by $W$. Set $R=H-1-z-X$. The input inequalities include
$$
 z\ge1,\quad X\ge z,\quad 0\le j\le1,\quad 0\le q\le z-1,\quad
 j+q\le X,\quad R\ge\max(X-j-q,1-j).
$$
The congruence supplies the additional inequality $j\le X-1$. The code optionally adds caps on the probabilities of three steps, four steps or at most four, or a proposed lower bound on the radical. These caps are **inputs to a sensitivity calculation**.

Eliminate four variables by pairing inequalities with opposite coefficients. Carry the nonnegative multipliers through all eliminations. For each of 45 problems [the saved output](results.json) gives a combination proving $H\ge h$ and a rational point $(1,H,z,X,j,q)$ meeting it. The program checks both directly against the input rows. The points certify optimality only in this linear relaxation. They need not describe prime powers.

| Inputs in the relaxation | Least $H/W$ | Corresponding upper bound on $W/H$ |
|---|---:|---:|
| Size and supply budgets | 3 | $1/3$ |
| Add the shortcut congruence | 4 | $1/4$ |
| Also cap four-step returns at $1/2$ | $13/3$ | $3/13$ |
| Instead cap returns by step four at $1/2$ | $9/2$ | $2/9$ |
| Instead require full radical share for $f=3$ | $14/3$ | $3/14$ |

In the second row the witness is $(1,4,1,1,0,0)$. In particular a rearrangement of just these inequalities cannot beat the quarter coefficient. The [intermediate argument](Intermediate.md) uses additional arithmetic to restrict how a genuine sequence could approach that boundary.

An order-selection experiment evaluates all 24 variable orders on four training systems. It minimizes the total number of opposing pairs combined, including repeats before deduplication. The selected order is $q,z,j,X$. On 42 different systems the chosen order costs 2,132 combinations versus 42,465 for the original order $z,X,j,q$. The original order was also the worst of the 24 in this test. These are work counts on related small systems. They exclude tuning cost and do not imply a corresponding wall-clock speedup. The 45 certificate problems include three training systems. One training system was reserved for tuning only.

## 3. Local arithmetic and replay

[The arithmetic controls](check.py) use actual prime powers. For $f$ in $3,5,17$ they test primes $E\equiv1\bmod4$ below 20,001 with $f\mid E+1$, odd primes $p\le1200$, and even $b=2,\dots,24$, plus $b=318$ for $p=13$ to exercise the large-$p$ branch. They retain paths with $v_E(G_{b+1}(p))=1$ and distinct bases. They test even $a$ from 2 through 240, rejecting local overdelivery. Two useful examples in $(f,a,E,p,b,J)$ notation are $(3,4,5,11,4,121)$ and $(3,2,1277,13,318,13)$. Neither is asserted to extend to an odd perfect number.

The run covered 1,042 paths, 124,750 compatible local assignments and 988 nontrivial shortcuts, including 165 with repeated copies. There were 280,000 abstract overlap checks, 150 rational stationary controls, and independent tests of the supporting drafts. Run `python3 -B run.py` from this directory with Python 3.10 or newer. It requires only the standard library, compares both JSON outputs to newly computed results, and reruns the four supporting checkers. See [the captured log](replay.log). Finite tests alone cannot certify the limiting arguments.
