# Counting side factors at arbitrary scales

[Overview](README.md) · [Exact checks](check.py) · [Earlier graph example](../two-obstructions/Trees.md)

Let $N$ be odd and perfect, with Euler prime $Q$ of arbitrary exponent and $s=\omega(N)-1$ ordinary primes. Suppose each ordinary exponent is in $\{2,4,6\}$. Write $G_j(x)=1+x+\cdots+x^{j-1}$ with $j=a_x+1$. Call a row pure when $G_j(x)$ is prime. Count outputs with multiplicity, so a prime square is split. No squarefreeness, bounded height ratio, bound on one-way arrows, or restriction on the Euler row is needed.

## 1. A bounded pure chain

**Lemma.** A chain of pure arrows has length at most 26. With just lengths 3 and 5 the bound is two.

In a word of successive lengths a repeated adjacent letter $j$ is impossible. A prime $G_j(x)>j$ is $1\bmod j$ by the order test, so applying $G_j$ again gives a proper multiple of $j$. Also $73$ is impossible since $G_7(x)\equiv1\pmod3$ for all $x$. To see why $53$ is impossible use the identity in [Fletcher–Nielsen–Ochem, §5](https://mathdept.byu.edu/~pace/OPNSieves_web.pdf),
$$
 G_3(G_5(x))=(x^2-x+1)(x^6+3x^5+5x^4+6x^3+7x^2+6x+3).
$$
Both factors exceed 1. Thus 3 can occur only initially, settling the two-length claim. Even if the second row splits, after a pure 5 step its 3 step has cofactor at least $x^2-x+1$ upon retaining any one prime copy. This is at least $\sqrt{G_5(x)}/2$ for $x\ge3$, since $G_5(x)<(3/2)x^4$ and $x^2-x+1\ge (2/3)x^2$.

For the remaining alternating pair use modulus 41. Every 5 or 7 output on an odd prime exceeds 41. An output of 3 can be smaller but cannot equal 41, as $3\nmid40$. For a proposed word start with all 41 residues and repeat
$$
 A\longleftarrow\{G_j(t)\bmod41:t\in A\}\setminus\{0\}.
$$
This superset of possible residues empties at the following steps. The final three nonempty sets are included for an independent check.

| Beginning and continuation | Last three sets | First empty step |
|---|---|---|
| $5757\ldots$ | $\{16,28\},\{35\},\{16\}$ | 27 |
| $7575\ldots$ | $\{16,28\},\{35\},\{16\}$ | 26 |
| $3575\ldots$ | see [recorded run](checks.log) | 24 |
| $3757\ldots$ | see [recorded run](checks.log) | 25 |

The last two entries use the initial 3 step. The [checker](check.py) evaluates the recurrence over all residues. No claim of an actual prime chain attaining 26 is made.

## 2. Incoming pure paths cannot branch freely

**Lemma.** Each prime is the target of at most two pure arrows. A prime with a pure outgoing arrow receives at most one.

For a fixed length the function $G_j$ strictly increases. A 3 output cannot equal a 5 or 7 output on odd prime bases. Otherwise $H_j(x)=4G_j(x)-3$ is a square. Put
$$
 U_5=2x^2+x+3/4,\qquad U_7=2x^3+x^2+3x/4+5/8.
$$
For $x\ge7$, $U_j^2<H_j<(U_j+1/8)^2$. Indeed $H_j-U_j^2$ is respectively $5x/2+7/16$ or $35x^2/16+49x/16+39/64$. The upper gaps are respectively
$$
 x^2/2-9x/4-15/64,\qquad
 x^3/2-31x^2/16-23x/8-7/16,
$$
positive by expanding at 7. The open intervals contain no integer since the endpoints are consecutive eighths. For $x=3,5$ the values are $481,3121$ and $4369,78121$, all nonsquares.

Thus only a 5 and a 7 output can meet. Their common prime is 1 modulo 5 and 7 by the order test, and 1 modulo 3 by the 7 polynomial. Every possible next row then has a proper divisor among $3,5,7$. This proves the lemma without deciding the general equal-repunit equation.

**A merger has no earlier arrows on either arm.** Suppose $G_7(x)=G_5(y)$. The common value is 1 modulo 5 and 7. The geometric sum gives $x=5$ or $x\equiv-1\pmod5$, and $y=7$ or $y\equiv-1\pmod7$. The first exceptional value cannot occur since $G_5(11)<G_7(5)<G_5(12)$. The second cannot occur since $G_7(3)<G_5(7)<G_7(5)$. Thus $x\ge19$ and $y\ge13$.

An arrow ending at $x$ cannot have length 7 by the adjacency rule, or 5 by reduction modulo 5. It cannot have length 3 since $G_3$ never takes the value 4 modulo 5. An arrow ending at $y$ cannot have length 5 by adjacency or 7 by reduction modulo 7. A length 3 would give $y\equiv1\pmod3$, whence $G_5(y)\equiv2\pmod3$ whereas $G_7(x)\equiv1\pmod3$. This exhausts the possibilities for pure arrows.

## 3. A rank bound for the side factors

Let $b$ be the number of split ordinary rows. Follow pure arrows until a split row or $Q$ is reached. The bases increase strictly along pure arrows. Each component of the pure arrows is either a path with at most 27 vertices, including its endpoint, or a merger of exactly three vertices. Hence
$$
 s+1\le27(b+1). \tag{1}
$$
With lengths 3 and 5 alone, the constant is 3 because even the endpoints have at most one pure input.

For **any** set $U$ of prime divisors, let $b_U$ count ordinary rows having at least two prime copies outside $U$. A split row not so counted must consume at least one copy in $U$. The exact incoming column sums give
$$
 \boxed{b_U\ge\lceil(s+1)/27\rceil-1-\sum_{r\in U}a_r.} \tag{2}
$$
For $U$ the $k$ smallest ordinary primes, $\sum_U a_r\le6k$. This counts $Q$ as an outside output. If $Q$ is included in $U$, charge $\alpha$ explicitly. In particular $U=\{r\mid N:r\le Y\}$ gives a numerical side-factor test at **every** threshold. For $Q>Y$, at least $\lceil(s+1)/27\rceil-1-6\pi(Y)$ rows have a second prime copy above $Y$.

One may also retain the actual sizes. Sort all $a_r$ copies of all primes dividing $N$ into $t_1\le t_2\le\cdots$. Let $c_p$ be the cofactor after deleting one largest prime copy from each ordinary row. Taking one unused copy per split row shows
$$
 \prod_{p\ne Q}c_p\ge\prod_{i=1}^{\lceil(s+1)/27\rceil-1} t_i.
$$
The count is by rank. The right side need not be a fixed power of $N$ when a few heights dominate.

## 4. Consequences for finiteness and exclusion

If $b_U\le B$ and $\sum_U a_r\le A$, then $\omega(N)\le27(1+A+B)$, hence effective finiteness by the [fixed-prime-count bound](../Mixed-branching-2026-12-23-FM51.md) in §5 there. The conclusion allows an arbitrary number of one-way arrows in the hypotheses.

There is an outright exclusion with a small-prime cutoff. For an integer $h\ge2$ suppose every divisor prime is $\ge h$. Then
$$
 2<\prod_{r\mid N}\frac r{r-1}\le \left(1+\frac1{h-1}\right)^{\omega(N)}.
$$
Consequently $\omega(N)>(h-1)\log 2$. If $27(1+A+B)\le(h-1)\log2$, no such number exists. For example a candidate with least prime above one million needs at least 25,672 split ordinary rows, even with the most favorable Euler exponent. These statements leave the unrestricted number of split rows open.

## 5. A direct nonexistence result, with no size cutoff

**Proposition.** At least two ordinary rows must split. This is independent of the least prime, Euler exponent, and the sieve.

Suppose $b\le1$. There are at most two components of pure arrows, each including its endpoint. Bound a component's contribution to $\sigma(N)/N$ by multiplying its local abundancies. A merger contributes less than $(19/18)(13/12)^2<1.24$ by §2. On a path starting at $x$, all successive primes exceed the squares of their predecessors. A tail starting at $y$ contributes at most
$$
 \prod_{p\text{ on tail}}(1-1/p)^{-1}\le (1-1/(y-1))^{-1}=(y-1)/(y-2),
$$
since the sum of reciprocals is bounded by $\sum_{i\ge1} y^{-i}$ and $\prod(1-u_i)\ge1-\sum u_i$ for $0\le u_i\le1$.

A path starting at $x\ge7$ therefore contributes less than $1.20$ using $(7/6)(48/47)$. A path starting at 3 or 5 that has no successor, or whose first length is at least 5, contributes at most $(x/(x-1))(x^4-1)/(x^4-2)$. This is less than 1.52 at 3 and 1.26 at 5. With first length 3 the bounds, using the exact first abundancy, are
$$
 (13/9)(12/11)<1.58,\qquad (31/25)(30/29)<1.29.
$$
No component by itself reaches 2. By distinctness of the heads, the only pair that can reach 2 consists of paths starting with $3\to13$ and $5\to31$. For instance $1.52\cdot1.29<2$, $1.58\cdot1.26<2$ and $1.58\cdot1.24<2$.

Now 13 cannot be the Euler prime, since $13+1$ would divide $2N$ and force 7, absent from both increasing paths. Also $31\not\equiv1\pmod4$. Thus both 13 and 31 occur to at least the second power, forcing
$$
 \frac{\sigma(N)}{N}\ge
 \frac{13}{9}\frac{31}{25}\frac{183}{169}\frac{993}{961}>2.
$$
This contradiction proves the proposition. It uses the actual abundancy values at the two heads, which the homogeneous graph model omits.
