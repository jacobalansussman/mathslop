# A fifth-power bound would suffice

Research draft · 20 December 2026

## What the reduction establishes

For a positive integer $m$ write $R=\operatorname{rad}(m)$, $H=m/R$ and $I(m)=\sigma(m)/m=U/D$ in lowest terms. Let $F_b(m)=H/D^b$.

**Proposition for review.** Every odd perfect number $N$ has a full prime power $x=p^a\parallel N$ with $a$ even and $m=N/x$ satisfying
$$
\boxed{ F_5(m)>N^{1/46}/10^{10}>10^{22}. }
$$
In particular, $m$ is odd and deficient, $4\nmid\sigma(m)$, and $U=2p^a$ with $p\nmid m$. The proof uses two established inputs, [Nielsen's lower bound of ten distinct primes](https://mathdept.byu.edu/~pace/BestBound_web.pdf) and [Ochem and Rao's bound $N>10^{1500}$](https://www.lirmm.fr/~ochem/opn/opn.pdf). It needs no radical estimate for perfect numbers, abc, spectral estimate or height conjecture.

**Sufficient conjecture.** For odd deficient $m$ with $4\nmid\sigma(m)$ whose reduced numerator is twice an even power of an odd prime outside $m$, suppose
$$
m\le10^{22}\operatorname{rad}(m)D(m)^5.
$$
Then no odd perfect number exists. This conjecture concerns a smaller family and has a larger right-hand side than the earlier cubic conjecture. It does not require $D=\sigma(U/2)$, which would put the perfect-number equation back in the hypotheses. Even a proof just above $m>10^{749}$ would suffice by the component bound below.

The proposition is a deduction from the two known size results. The proposed denominator inequality remains open. No formal verification or priority claim is made.

## 1. Deleting a nonspecial component

Because $v_2(\sigma(N))=1$, there is exactly one component of odd exponent. Its prime and exponent are both 1 modulo 4. Indeed an even exponent gives an odd divisor sum, and for an odd exponent the geometric sum factors as $(1+p)(1+p^2+\cdots+p^{a-1})$. Thus write
$$
N=\pi^e A,\qquad A=\prod_{i=1}^h x_i,\qquad x_i=p_i^{a_i},\quad a_i\ge2\text{ even},\qquad h\ge9.
$$
For any full prime power $w$ of $N$, the relation $\sigma(w)\mid2N$ and $\gcd(w,\sigma(w))=1$ give $w^2<2N$. In particular $A>\sqrt{N/2}>10^{749}$ and every deletion exceeds the same bound.

For $m_i=N/x_i$, multiplicativity gives $I(m_i)=2x_i/\sigma(x_i)<2$. This is already reduced because $\sigma(x_i)$ is odd and coprime to $x_i$. Also $\sigma(m_i)\mid2N$. Put $g_j=\sqrt{x_j}/p_j\ge1$, $K=(2/3)^5$, and $M=\max_i F_5(m_i)$. Using $\sigma(x_i)<3x_i/2$ gives, for every $i$,
$$
F_5(m_i)>K\,\pi^{e-1} A^{1/2}x_i^{-11/2}\prod_{j\ne i}g_j. \tag{1}
$$

## 2. Three bounded nonspecial primes

We first prove
$$
M>K\,4096^{-88/35}\pi^{e-1} A^{1/35}. \tag{2}
$$
If $h\ge12$, remove a smallest $x_i\le A^{1/12}$. The exponent in (1) is at least $1/2-11/24=1/24$. If any $x_i<1000$, remove it and use $A>10^{749}$ and $A^{1/2-1/35}>1000^{11/2}$. Hence we may assume $9\le h\le11$ and all $x_i\ge1000$.

Consider the block $L$ consisting of $\pi^e$ and the two components with smallest nonspecial **bases**. We claim $I(L)\le255/128$. For three distinct odd primes, the product of their limiting factors $r/(r-1)$ is at most $255/128$ except for the triples $(3,5,t)$ with $t=7,11,13$. By monotonicity it suffices to compare $(5,7,11)$, $(3,7,11)$ and $(3,5,17)$ outside that list.

For an exceptional triple and $e\ge5$, each of the three finite-to-limit factors $1-r^{-a-1}$ exceeds $999/1000$. Even $(3,5,13)$ then gives $I(L)>2$, impossible for a divisor of $N$. For $e=1$, keep the special factor exact and take limits only on the two nonspecial ones.

| Triple | Special prime | Resulting product |
|---|---:|---:|
| $3,5,7$ | 5 | $21/10$ |
| $3,5,11$ | 5 | $99/50$ |
| $3,5,13$ | 5 | $39/20$ |
| $3,5,13$ | 13 | $105/52$ |

The two entries above 2 stay above 2 after multiplying by $(999/1000)^2$. The other two are below $255/128$. This proves the claim.

There are at most nine remaining bases. If all exceeded 4096, we would have
$$
2=I(N)<(255/128)(4097/4096)^9<2.
$$
Consequently at least three nonspecial bases are at most 4096.

## 3. Averaging nine different deletions

Choose nine nonspecial components, including three with bases at most 4096. Label these three first. Write $B=\prod_{i=1}^9 x_i$, $W=A/B$. In (1) retain $g_j\ge\sqrt{x_j}/4096$ for $j\le3$ when $j\ne i$, and replace the other $g_j$ by 1.

Take the weighted geometric mean of the nine right sides. Assign weight $17/105$ to each of the first three deletions and $3/35$ to each of the other six. The weights sum to one. The exponent of each of the first three $x_j$ is
$$
1/2-(11/2)(17/105)+(1/2)(1-17/105)=1/35.
$$
For each other $x_j$ it is $1/2-(11/2)(3/35)=1/35$. The cost in powers of 4096 is $3(1-17/105)=88/35$. The maximum is at least the geometric mean, so
$$
M>K\,4096^{-88/35}\pi^{e-1}W^{1/2} B^{1/35}.
$$
Using $W\ge1$ proves (2). The extra factors from the three small bases make this averaging work even at the minimum number of primes.

## 4. Accounting for the special prime

If $e\ge5$, then $e-1\ge e/35$ and (2) already gives $M>N^{1/46}/10^{10}$.

For $e=1$, the prime $\pi$ divides $\sigma(A)$, so some nonspecial component $z$ has $\pi\mid\sigma(z)$ and $z>2\pi/3$. At least eight other nonspecial components remain. One of them has size at most $(A/z)^{1/8}$. Its deletion in (1) gives the second estimate
$$
M>K(2/3)^{11/16} A^{-3/16}\pi^{11/16}. \tag{3}
$$
Take weights $245/253$ on (2) and $8/253$ on (3). The powers of $A$ and $\pi$ both become $1/46$. This step bounds the maximum across deletions. It never assumes that one deletion separately realizes both lower bounds. Hence
$$
M>(2/3)^{5+1/46}4096^{-56/23} N^{1/46}>N^{1/46}/10^{10}.
$$
The last comparison is equivalent to $(3/2)^{231}4096^{112}<10^{460}$. Finally $1500>46(22+10)$ proves the claimed numerical threshold.

## 5. A scale-dependent alternative

The same proof allows a small power of $m$ in place of the fixed constant. In the same restricted family, the single inequality
$$
m^{69/70}\le R D^5
$$
would also rule out odd perfect numbers. Indeed $1500(1/46-1/70)>10$, so the guaranteed deletion has $F_5(m)>N^{1/70}>m^{1/70}$. The two proposals have different strengths at different scales.

## 6. Checks and remaining problem

Run `python verify_quintic_reduction.py` to reproduce the rational comparisons, weights, exponents and constants. The computation does not check the universal mathematical argument or the two published inputs. The accompanying Odd-perfect-denominator-forest.md develops a separate exact search and discusses why the height approach still leaves exceptions.

A next problem is to bound the repeated factors of odd deficient $m$ whose divisor sums have only one odd prime outside their support. In the proposed family every prime of $m$ receives **at most** its own exponent from the divisor sums. All but one odd prime outside $m$ are forbidden. At the exceptional outside prime the total incoming valuation must be even. These conditions hold regardless of whether $D$ equals the particular geometric sum associated with a deletion. The stronger universal inequality remains unproved.
