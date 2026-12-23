# High valuations and a one-unit deficit in seven odd perfect number cases

**MathSlop · 23 December 2026 · AI-assisted, computer-assisted proof draft for independent review**

[Returns.pdf](Returns.pdf) · [Returns.tex](Returns.tex) · [Returns-checks.zip](Returns-checks.zip) · [Cancellation series](../README.md) · [Previous overlap study](../cycle-overlap/)

## Result

Suppose $N$ is odd and $\sigma(N)=2N$. For each exact power $p^{a_p}$ put $n_p=a_p+1$ and $S_p=\sigma(p^{a_p})$. Draw $p\to q$ when the odd prime $q$ divides $S_p$. A one-way arrow is an arrow without a reverse.

**If there is exactly one one-way arrow and every length $n_p$ is prime, the Euler prime $Q$ exceeds one million.** This excludes all seven remaining cases in the overlap paper under its two extra hypotheses. Unrestricted finiteness and nonexistence remain open.

The [Python census](verify.py) starts from all $Q\le10^6$ of the necessary form $2y^a-1$ with $y$ an odd prime. Just 36 have odd prime multiplicative order of $y$ modulo $Q$. Elementary tests and 12 witnesses rechecked from the [FM50 pool](../verify_FM50_20261223.py) reduce these to seven. This step includes the earlier exclusion of $679033$.

## Where one copy goes missing

In each remaining case $Q=2y-1$ and $M=n_y=\operatorname{ord}_Q(y)$. The one-way arrow is $y\to M$. The exponent of $y$ is $M-1$, and $Q+1$ contributes exactly one copy. The other suppliers are exactly the distinct primes dividing

$$
R=\frac{1+y+\cdots+y^{M-1}}{QM}<y^{M-2}.
$$

Write $h_p=v_y(S_p)$ for the contribution of a returning prime. If every $p\ge y^{h_p}$, then their product forces $\sum h_p\le M-3$. A supplier that could close the gap must be the least positive representative of a root of unity modulo some $y^h$. There are only $M-2$ precisions to check. Reducing each lifted root through those precisions and testing $p\equiv1\bmod 2M$ leaves 68,510 prefixes out of 4,474,896,636. **None divides $R$.** No factorization of the large cofactors is needed.

| $Q$ | $y$ | $M$ | Copies required after $Q$ | Upper bound | Divisibility tests |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 6,361 | 3,181 | 53 | 51 | 50 | 28 |
| 271,177 | 135,589 | 11,299 | 11,297 | 11,296 | 5,698 |
| 287,257 | 143,629 | 11,969 | 11,967 | 11,966 | 6,014 |
| 318,841 | 159,421 | 2,657 | 2,655 | 2,654 | 1,319 |
| 747,673 | 373,837 | 31,153 | 31,151 | 31,150 | 15,421 |
| 949,513 | 474,757 | 39,563 | 39,561 | 39,560 | 19,611 |
| 978,217 | 489,109 | 40,759 | 40,757 | 40,756 | 20,419 |

## Two related results

- **Composite lengths.** Keep one of these triples, Euler exponent one, the single one-way arrow and $n_y=M$. Allow arbitrary lengths at other regular primes. Then some supplier dividing $R$ must have a length divisible by one of $3M,5M,3y,5y,My,y^2$. In particular a composite length of at least $3M$ is necessary. Page 7 includes an extra test for order 15.
- **The local calculation at $M$.** Suppose $H>50000$ is prime and all distinct prime outputs of $M$ return with odd prime lengths, contribute $H-2$ copies in total, and include at least two primes congruent to one modulo $M$. Sharing the same order $H$ rules out compensating for their sizes using only small representatives of valuation at most 256. Some return must have valuation at least 257. Pages 8–9 give this separate implication. The main exclusion does not depend on it.

The connection to [recursive ATG](../../../recursive-atg/) and [digit compatibility](../../../abc-reconstruction/pascal/) is the choice of what to preserve. The same supplier must satisfy an outgoing size bound, an incoming valuation and compatible residues at every depth. The arithmetic proof uses no conjectural reconstruction or abc assumption.

## Reproduce

Use Python 3.11 or later with assertions enabled and the standard library. The two C++ programs use a 64-bit Linux build, C++17, GMP with C++ headers and OpenMP. The full run takes several minutes on eight CPU threads. The optional argument to the columns executable selects a single Euler prime, for example 6361.

~~~sh
g++ -O3 -std=c++17 -fopenmp columns.cpp -lgmpxx -lgmp -o /tmp/ms-columns
OMP_NUM_THREADS=8 /tmp/ms-columns > /tmp/ms-columns.log
diff -u columns.log /tmp/ms-columns.log

g++ -O3 -std=c++17 -fopenmp lifts.cpp -lgmpxx -lgmp -o /tmp/ms-lifts
OMP_NUM_THREADS=8 /tmp/ms-lifts 256 > /tmp/ms-lifts.log
diff -u lifts.log /tmp/ms-lifts.log

python3 -B verify.py --logs > /tmp/ms-returns.log
diff -u checks.log /tmp/ms-returns.log
~~~

| Check | Program | Recorded output |
| --- | --- | --- |
| Theorem 1, full search in the seven columns at $y$ | [columns.cpp](columns.cpp) | [columns.log](columns.log) |
| Census, direct checks, order 15, log structure | [verify.py](verify.py) | [checks.log](checks.log) |
| Proposition 3, separate local calculation at $M$ | [lifts.cpp](lifts.cpp) | [lifts.log](lifts.log) |

Python independently checks the full smallest example and the first four precisions in each other example. The large search relies on the C++ program. This is a proof draft with exact finite computations and no Lean certification. The [archive](Returns-checks.zip) includes the PDF, TeX, programs and logs. Tectonic is needed only to rebuild the PDF.
