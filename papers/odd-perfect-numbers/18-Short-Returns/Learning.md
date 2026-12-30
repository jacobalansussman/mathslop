# A recursive estimate and its arithmetic checks

Jacob Sussman · Computational note for independent review · 30 December 2026

## 1. Where a bound improves under reuse

Each application of [Section 4 of the return proof](Return.md) replaces a whole level of suppliers by a few representatives and a residual fraction. If the normalized loss is $z$, the elementary constants in the proof allow a residual of order $z^{1/8}$. The next level uses that residual as part of its input. Each additional step therefore magnifies a weak estimate. This is a natural place to optimize the exponent.

[The search](learn.py) takes a finite menu of estimates supplied by the mathematical argument. It represents an error term by a pair $(u,v)$ meaning $z^u T^v$ for the cutoff $T$. It tests every intersection of the linear exponents $u-bv$ for $T$ of order $z^{-b}$ and keeps the largest possible minimum on $[0,1]$. The four terms are
$$
                z,\quad zT,\quad T^{-1},\quad
                z^{1/2} T^{r+(1+l)/2}.
$$
Here $r$ measures the cost of summing a spacing bound over residue classes. The parameter $l$ is the polynomial cost charged to a log factor, with $l=0$ meaning that logarithms are tracked separately. For each of four training pairs the search finds the exact optimal power. It then fits an integer affine function of $r,l$ to the **reciprocal** of that power. Among coefficients from zero through six each, the unique fit was
$$
                  \frac1{\text{power}}=3+2r+l .
$$
All 31 remaining parameter pairs in the test grid matched the rational optimizer. This identity follows directly by balancing the last two terms. Neither of the first two is worse there for $r,l\ge0$. The held-out cases are variations of the supplied inequalities, not independent theorem-discovery tasks.

## 2. Checking the sharper input against prime arithmetic

For the prime-length part of one label in the proof, write $d=c+1=\ell$. The largest retained base $y$ satisfies $c\log y\le s+V$. Thus (3) of that argument actually bounds each remaining height by
$$
                 10\sqrt{c(s+V)(V+\log(2d))}.
$$
Summing separately over residue classes costs a factor $O(T)$, giving $r=1$. To remove the factor, take $d\ge11$. Under the same small-loss cutoff $v_x\le(\log x)/4$, the quantity $u_x$ is at least $(4/5)d\log x$. For any two such bases the [common-order inequality](dispersion/README.md) bounds the ratio of their ordered logs below by $d/2$. This bounds the **entire** tail of the label by an absolute constant times its largest remaining term. For $d<11$ the bounded number of classes suffices. This justifies $r=0$.

For $0<z\le1$ take $T=12(z\log(e/z))^{-1/3}$. Then $V\le sz$ and $1\le sz$ imply $V+\log(2T)\ll sz\log(e/z)$. Summing as in the proof gives a sharper admissible single-level estimate
$$
           \frac{\text{remaining height}}s
                    \ll (k+1)\big(z\log(e/z)\big)^{1/3}.
$$
The constant is absolute. The explicit gap in the main draft deliberately uses the coarser constants already proved there.

| Level estimate | First application | After three applications |
|---|---:|---:|
| Coarse proof | $1/16$ | $1/1024$ |
| Count residues separately | $1/10$ | $1/250$ |
| Compare orders within a label | $1/6$ | $1/54$ |

The entries are powers of the original failure budget, starting with its square root. Logarithms and constants are omitted from this table. Larger powers give smaller residuals for small inputs. The search optimizes and reuses estimates within a predetermined grammar. The additional arithmetic argument is what licenses the improved input.

## 3. The earlier examples and the infinite system

[Path controls](paths.py) reuse the ten prime lists in [the earlier word experiment](https://github.com/jacobalansussman/mathslop/blob/ff9b62c3248bd1705c783809dc21adbfce3a950d/papers/odd-perfect-numbers/14-Global-Incompatibility/language.py), as well as the mixed assignments from [QuarterGap](https://github.com/jacobalansussman/mathslop/blob/93cb6bc32fb3be8823e67b8a6201b277b81f593f/papers/odd-perfect-numbers/05-Harmonic/QuarterGap.md) and [the inverse experiment](https://github.com/jacobalansussman/mathslop/blob/ff9b62c3248bd1705c783809dc21adbfce3a950d/papers/odd-perfect-numbers/17-Stationarity/Learning.md). In each case we compute the multiplicities directly. Unfilled demand loses probability. No outside supply is imputed.

We tested every starting vertex and $L=2,4,10,318$, with horizon nine and no first-step filter. Direct expansion and backward recursion agreed in all 308 cases. In 144 cases more than one first-return time contributed. The largest probability of returning within the specified horizon and thresholds was $1/4$. These are incomplete networks, so this last number has no force as a bound on perfect numbers. We also tested 140 synthetic balanced systems with a rare diversion, checking 2,456 choices of a retained set.

**A check against the infinite construction.** Consider the [two-queue example](https://github.com/jacobalansussman/mathslop/blob/cfe5b5e86200ba51ec1d41895a6f2c9e7360adc8/papers/odd-perfect-numbers/16-Distribution/Returns.md), with the bounds on $b_i,c_i$ in [the previous escape estimate](https://github.com/jacobalansussman/mathslop/blob/ff9b62c3248bd1705c783809dc21adbfce3a950d/papers/odd-perfect-numbers/17-Stationarity/infinite/README.md). From $v_i$ or $t_i$ the first step is to a later $t_j$ except with probability $b_i$ or $c_i$, both tending to zero. From $t_j$ the probability of any one transition is at most $\max(c_j,1/a_{t_j})$, since the additional suppliers each furnish one copy. This tends to zero uniformly for $j>i$. Hence for fixed $L$, even the probability of passing the **second** transition threshold tends to zero. The infinite construction evades short returns by dispersion. It is not a counterexample to the new bound.

The finite test found 47 primes meeting the specified initial congruences in the sampled progression for the start $13,7$. The smallest was 9,239. This exercises only the initial local conditions. The limiting argument uses the published construction rules, not a finite simulation of the entire system.

## 4. Reproduction

Run `python3 -B run.py` with Python 3.10 or newer and the standard library. The program recomputes [the data](results.json) and checks it byte for byte before running three auxiliary checkers. [Arithmetic controls](checks.py) cover 450 polynomial lifts, 17,544 degree margins, 616 Padé determinants, 89,316 local two-base congruences and 11,688 budget inequalities. There are separate controls for dispersion, exit times and stationary distributions. See [the full replay](replay.log). The proofs for arbitrary sizes are mathematical drafts, without formal certification.
