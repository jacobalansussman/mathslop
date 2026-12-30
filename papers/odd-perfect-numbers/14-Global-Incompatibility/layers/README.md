# Uniform losses at every return time in an equal-exponent layer

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

This note extends the product argument for three-step returns in the [square layer](https://github.com/jacobalansussman/mathslop/blob/364be42a83a93831dc5c118958e6d2b169f36111/papers/odd-perfect-numbers/10-Cycles/Square-part-three-step-2026-12-21.md). The extension is a mathematical deduction. The program checks examples and algebra. We make no priority or formal verification claim.

[First arrivals and mixed exponents](RENEWAL.md) gives a second approach and an all-time bound with different exponents when each length is composite.

## 1. Statement

Suppose $N$ is odd and $\sigma(N)=2N$. Fix an even exponent $d\ge2$, write $e=d+1$ and $G_e(x)=1+x+\cdots+x^{e-1}$. Use the sets

$$
 S_d=\{p:p^d\parallel N\},\qquad T_d=\{p\in S_d:p\nmid e\}.
$$

For any subset $T$ of $S_d$ use the matrix
$$
 Q_{px}=v_p(G_e(x))/d\qquad(p,x\in T)
$$
with rows indexed by demands and columns by suppliers. Row sums are at most one by perfection. Thus $(Q^n)_{pp}$ measures the probability of returning at step $n$ while staying in $T$. It includes walks that returned earlier.

**Proposed theorem.** For $T=T_d$ and every integer $n\ge1$,
$$
 (Q^n)_{pp}\le 1-\eta_d,\qquad
 \eta_d=\begin{cases}
 1/[d(4d^2+1)]& e\ \text{prime},\\
 1/d^2 & e\ \text{composite}.
 \end{cases}
$$

If $e$ is a prime power we can use the **entire** $S_d$ with gap $\min(\eta_d,d^{-d-1})$. In fact this also holds when all prime divisors of $e$ occur in $S_d$, with $d^{-d-1}$ then replaced by $d^{-(d+1)\omega(e)}$.

For **every** even $d$, with no exclusions in $S_d$, put $M=(d+1)\omega(e)$ and $L=M+3$. Section 6 gives the weaker uniform gap
$$
                 \varepsilon_d=\frac{1}{2d^{2L}}.
$$

The time and layer size do not enter these gaps. They deteriorate with $d$. The statement neither bounds paths that switch exponents nor forces a uniform probability of escaping by any given time. Earlier arguments in this project give much better constants in the square case.

## 2. A product that charges each supplier once

Discard vertices lying outside the strongly connected component of the starting vertex $p$ in the directed graph $y\to x$ when $Q_{yx}>0$. This leaves every diagonal return at $p$ unchanged. If $p$ is on no directed cycle then all such returns vanish. Otherwise use this square submatrix in Sections 2–3, still denoted by $Q$, with vertex set $C\subseteq T_d$.

Every $x\in C$ receives a supply from some $z$ in $C$, so $x\mid G_e(z)$. Since $x\nmid e$, the order of $z$ modulo $x$ is a divisor of $e$ greater than one. Thus some prime $\ell\mid e$ divides $x-1$. Consequently $\ell\mid G_e(x)$ but $\ell\notin C$. This gives
$$
 \prod_{y\in C} y^{d Q_{yx}}\le G_e(x)/\ell < x^d .
$$
Here $G_e(x)/x^d<x/(x-1)\le3/2$. For the column of heights $h_x=\log x$, we obtain $h^\top Q\le h^\top$. By nonnegativity, for every integer $t\ge0$,
$$
 f_x=(Q^t)_{xp}\quad\Longrightarrow\quad
 0\le f_x\le1,\qquad \sum_{x\in C} f_x\log x\le\log p. \tag{1}
$$
This accounts for all returning paths to the same destination at once.

Consider a row $y\in C$ of sum one. Write $x_i$ for its distinct suppliers and $m_i=dQ_{y x_i}$, so $\sum_i m_i=d$. A full single supplier has $x_i>y$ by $y^d\le G_e(x_i)/\ell < x_i^d$. The useful distinction is between the multiplicity-weighted transition probabilities and the product of **distinct** supplier bases. We show
$$
 \prod_i x_i> y^{1+\delta}, \qquad
 \delta=\begin{cases}
 1/(4d^2)& e\ \text{prime and there are at least two suppliers},\\
 1/(d-1)& e\ \text{composite, even with one supplier}.
 \end{cases}                                                    \tag{2}
$$

### Composite lengths

For $y^{m_i}\mid G_e(x_i)$ let $t$ be the order of $x_i$ modulo $y$. If $t<e$, then $t\le e/3$ and $G_e(x_i)/G_t(x_i)$ reduces to $e/t\not\equiv0\bmod y$. If $t=e$, take any prime $s\mid e$. Then $G_s(x_i)$ is coprime to $y$, and $G_e(x_i)/G_s(x_i)$ has degree $e-s$. In either case $y^{m_i}$ divides a polynomial value with coefficients zero or one and degree at most $d-2$. Hence $y^{m_i}<x_i^{d-1}$. Multiply over $i$ to get (2). This step uses no residue constraint on $x_i$.

### Prime lengths

Here $e$ is prime and all bases in $C$ are $1\bmod e$. For each supplier $x_i^{d}>y^{m_i}$. If any $x_i>y$, a second supplier gives a gain greater than $1/d$ in the exponent of the product. Assume all $x_i<y$.

Choose $x$ of smallest multiplicity $m$ and any other supplier $z$. They have order $e$ modulo $y$ and satisfy $x^e=z^e=1\bmod y^m$. The nontrivial roots modulo $y$ are the $d$ nonidentity powers of $x$. Each such root has at most one lift to a root modulo $y^m$, since $y\nmid e$ and the derivative of $X^e-1$ is nonzero at the root. This last assertion follows by expanding at each successive lift modulo $y^{j+1}$. Thus
$$
 z\equiv x^k\pmod{y^m},\quad 1\le k\le d.
$$
Equality at $k=1$ is impossible for distinct bases below $y$. For $k<d$, primality of $z$ rules out $z=x^k$, so $x^k>y^m$. Its logarithmic exponent gains at least $m/[d(d-1)]$ over $m/d$.

When $k=d$, $xz\equiv1\bmod y^m$, so $xz>y^m$. If $m\ge2$, or if there is a third supplier, this proves (2). For $d=2$ the only remaining case would require $x+z+1=y$, impossible modulo three since $x,z,y\equiv1\bmod3$. Indeed two distinct roots below $y$ have sum $-1$ modulo $y$.

The remaining case has $d\ge4$, $m=1$, multiplicities $1,d-1$. Put
$$
 xz=1+c y,\quad G_e(x)=b y,\quad u=xz/y,\quad
 H(x)=\sum_{i=1}^d i x^{d-i}.
$$
The integer $x^dG_e(z)=\sum_{i=0}^d x^{d-i}(1+cy)^i$ is divisible by $y^2$. Expanding modulo $y^2$ shows
$$
 y\mid b+cH(x).
$$
All terms are positive. We have
$$
 \begin{aligned}
 y&\le b+cH(x)<u x^{d-1} C_0,\\
 C_0&=\frac{x}{(x-1)z}+\left(\frac{x}{x-1}\right)^2 .
 \end{aligned}
$$
Indeed $b/(u x^{d-1})=G_e(x)/(x^d z)$, $c<u$, and the series for $(1-1/x)^{-2}$ bounds $H(x)/x^{d-1}$. Since $x,z,y\ge 2e+1\ge11$, we get
$$
 C_0\le 1+\frac3{2e}+\frac1{(2e)^2}
 <\left(1+\frac1{2e}\right)^3,
 \qquad C_0^d<\exp(3/2)<3^{3/2}<y^{3/4}.
$$
Also $z^d>y^{d-1}$ gives $x<u y^{1/d}$. Substitution yields $y^{1/d}<C_0 u^d$, hence $u>y^{1/(4d^2)}$. This proves (2).

## 3. The all-time conclusion

Follow full single-supplier rows from $p$ until a split or loss of mass. The base strictly increases at each such step, so if all $n$ steps are full and single, return at time $n$ is impossible. Otherwise the first row $y$ that differs has $y\ge p$. A deficient row loses at least $1/d$. For a saturated split use (1) with the remaining step count after taking that row. Then (2) implies
$$
 \frac{\sum_i (1-f_{x_i})\log x_i}{\sum_i \log x_i}
 \ge 1-\frac{\log p}{\sum_i\log x_i}
 \ge \frac{\delta}{1+\delta}.
$$
Some supplier loses at least this fraction. It is selected with probability at least $1/d$, proving the asserted $\eta_d$.

## 4. Restoring exceptional targets

For the full $S_d$ suppose every prime divisor of $e$ belongs to $S_d$. Each cyclic vertex $x\nmid e$ has $x-1$ divisible by some prime $\ell\mid e$, as in Section 2. Its row $G_e(x)$ contributes at least one copy of $\ell$. There are at most $d$ such contributions per $\ell$ since $\ell^d\parallel N$. Counting also the exceptional vertices, there are at most $M=(d+1)\omega(e)$ cyclic vertices.

There is no nonempty subset of a component whose rows have full mass within the subset. Otherwise for the product $A$ of its exact prime powers we would have $A\mid\sigma(A)$, yet $1<\sigma(A)/A<2$ by proper-divisor deficiency. It is proper because $A$ contains only even exponents and $N$ has an odd exponent at some prime. Thus from every state in the component there is a path to lost mass in at most $M$ steps, with probability at least $d^{-M}$. At any shorter positive time $n$ the diagonal cannot be one either. Indeed certainty of return would persist at every multiple of $n$. The entries are multiples of $d^{-n}$, giving the same gap. For a prime power $e$ the only other possibility is that no prime divisor of $e$ lies in $S_d$, already handled.

## 5. A version for suppliers outside the component

In applying the product estimate elsewhere one may not know $x_i\equiv1\bmod e$. Let $y$ be any odd prime with $y\nmid e$. Suppose distinct odd prime suppliers $x_i$ satisfy $y^{m_i}\mid G_e(x_i)$ for positive $m_i$ summing to $d$, and $\prod_i G_e(x_i)/x_i^d\le2$. This last condition holds when the exact powers are part of an odd perfect number. For composite $e$ the same bound (2) holds. For prime $e$ and at least two suppliers,
$$
                 \prod_i x_i > y^{1+1/d^2}/6.                 \tag{3}
$$
For any nonempty subset the product of its bases is greater than $(y^{\sum m_i}/2)^{1/d}$ over that subset by integrality and the assumed abundancy bound, with strictness because all the divisor sums are odd and the base product is odd. Thus a supplier greater than $y$ suffices together with any other. For $d=2$ with both bases smaller, the larger is greater than $y/3$ by the root sum and the smaller exceeds $\sqrt{y/2}$. For $d\ge4$ and all suppliers smaller, use the same powers modulo $y^m$. When $k<d$, the gain $m/[d(d-1)]$ covers the extra exponent in (3) and the other factors lose at most $2^{1/d}$. For inverse pairs with $m\ge2$ or with additional suppliers, the conclusion follows from $xz>y^m$ and the same subset bound. In the remaining inverse pair, $C_0\le 11/4$ for $x,z\ge3$ and $x<2^{1/d}u y^{1/d}$. Therefore $y^{1/d}<6u^d$ as required.

This local product gain alone does not give (1) for arbitrary paths in the full graph. The gain per fixed exponent, the return time and the loss due to mixing layers have to be tracked separately.

## 6. Full layers via disjoint time windows

Here we handle composite $e$ when some of its prime divisors occur in $S_d$ and others do not. The other cases follow from Sections 1–4 with stronger constants. As before, work inside one cyclic strongly connected component $C$ containing $p$. The argument against closed subsets in Section 4 applies to this component as well.

Call a supplier $x\in C$ exceptional for this argument if no prime of $G_e(x)$ lies outside $C$. At most $M=(d+1)\omega(e)$ suppliers are exceptional. Indeed if $x\nmid e$, its occurrence on a cycle gives some prime $\ell\mid e$ dividing $x-1$. This forces $\ell\mid G_e(x)$, and for an exceptional supplier we must have $\ell\in C$. It can receive only $d$ copies. There are also at most $\omega(e)$ possible $x\mid e$.

Suppose $(Q^n)_{pp}>1-\varepsilon_d$. The absence of closed subsets excludes a diagonal equal to one at any positive time. By the grid of step probabilities, $n>2L$. Write $f_t(x)=(Q^t)_{xp}$. Two elementary consequences will be used.

* For $0\le t\le n$ we have $\max_x f_t(x)>1-\varepsilon_d$, since the maximum cannot increase with $t$.
* If a vertex $x$ is reachable from $p$ in $a\le L$ steps then $f_{n-a}(x)>1-d^L\varepsilon_d$. This follows by conditioning on a particular path, whose probability is at least $d^{-L}$.

No vertex is reachable from $p$ at two different times $0\le a<b\le L$. Otherwise, putting $j=b-a$,
$$
 f_{n-a}(x)\le f_{n-b}(x)(Q^j)_{pp}+1-f_{n-b}(x),
$$
whence $(Q^j)_{pp}>1-2d^L\varepsilon_d=1-d^{-L}$, contradicting the grid. In particular $p$ has no return walk of length at most $L$. During any interval of $L$ consecutive times, a walk starting at any $x$ can visit $p$ at most once. Treating lost mass as absorption outside $C$ gives
$$
 \sum_{t\in J} f_t(x)\le1
 \qquad\text{for every interval }J\text{ of at most }L\text{ times}.       \tag{4}
$$

Let $h_x=\log x$, $b_x=\log(G_e(x)/x^d)$ and $H_t=h^\top f_t$. The product of the abundancies on $C$ is at most two. Thus
$$
 d(H_{t+1}-H_t)
 \le\sum_{x\in C} b_x f_t(x)-(\log3)\sum_{x\ {\rm not\ exceptional}} f_t(x),
 \qquad \sum_x b_x\le\log2 .
$$
For any full interval of $L$ times in $[0,n-1]$ the first term totals at most $\log2$ by (4). The second sum before multiplication by $\log3$ totals at least $L(1-\varepsilon_d)-M\ge2$ by the maximum bound and (4) for the exceptional suppliers. A shorter remainder costs at most $\log2$. Consequently, grouping times $0,\ldots,t-1$ into full intervals and a possible remainder gives
$$
 H_t < H_0=\log p\qquad (L\le t\le n)
$$
since $2\log2<2\log3$.

For $p\nmid e$, the row at $p$ must be saturated because otherwise it loses at least $1/d$. The composite case of (2) applies even if some suppliers divide $e$ or have no leaked factor. It only requires that the demand $p$ be coprime to $e$. Use $H_{n-1}<\log p$ in place of (1) in the weighted average from Section 3, also valid for one supplier in this case. This gives loss at least $1/d^2$, impossible.

For $p\mid e$, take any path of length $L$ from $p$ in the component. Its $L+1$ distinct vertices include some $x>p$ since $p\le d+1$. Suppose $x$ is reached at time $a$. Now
$$
 H_{n-a}>(1-d^L\varepsilon_d)\log(p+1)>\log p .
$$
Indeed $\log(1+1/p)\ge1/(p+1)$, $\log(p+1)<p+1$ and $2d^L>(d+2)^2$ since $L\ge d+4$. This is the final contradiction.

The window argument uses both an arithmetic estimate on how many suppliers can avoid leakage and the impossibility of two short visits. With no bound on exceptional suppliers, (4) alone cannot pay for height drift.

## Checks

Run `python3 check.py` in this directory. The script uses integer comparisons on actual divisor-sum incidences, including an inverse-pair lift. It also checks a small substochastic-matrix control, time-window margins through $d=300$ and disjoint-visit bounds on layered graphs. The row search tests local constraints. No example is taken to be an odd perfect number.
