# An escape rule for two stationary weights

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

An odd perfect number would assign a positive integer weight to every
prime in its support. Pick the least prime of weight $m$ and, if it
exists, the least prime of weight $2m$. **At least one of these primes
must send an odd factor outside those two weight classes.** There is no
restriction on the weights, primes or exponents elsewhere.

In particular the largest primitive weight is at least three. The local
conclusion can still eliminate a configuration when the largest weight
is arbitrarily large. The proof uses the narrow interval between a
prime power and its divisor sum twice, with a parity constraint each
time. It includes the exceptional identity $\sigma(3^4)=11^2$.

## 1. Integer weights and a maximum principle

Suppose $N=\prod_{p\in S} p^{a_p}$ is odd and $\sigma(N)=2N$. Write

$$
G_p=1+p+\cdots+p^{a_p},\qquad M_{pq}=v_q(G_p)\quad(q\in S).
$$

Every odd prime dividing any $G_p$ belongs to $S$. Call such a prime
a target of $p$, counted with multiplicity. We have $M_{pp}=0$ and
$\sum_p M_{pq}=a_q$. Exactly one prime $E$ has an odd exponent,
since $G_p$ is even precisely for odd $a_p$ and the total valuation at
two is one. Thus $G_E$ contains a single factor two. All other primes
are called ordinary.

The directed graph from sources to targets is strongly connected.
Indeed a sink component $C$ satisfies

$$
1<\prod_{p\in C}\frac{G_p}{p^{a_p}}
= 2^{\mathbf{1}_{E\in C}}\prod_{q\in C}q^{-\sum_{p\notin C}M_{pq}}.
$$

It contains $E$ and has no incoming edge, since each odd prime is at
least three. Every component of a finite directed graph reaches a sink,
so $C=S$.

Use the reverse walk $P_{qp}=M_{pq}/a_q$. Its stationary law is
$\pi_p=a_p w_p/\sum_r a_r w_r$ where the unique primitive positive
integer vector $w$ satisfies

$$
\sum_q M_{pq} w_q=a_p w_p. \tag{1}
$$

For an exact construction let $L=\operatorname{diag}(a)-M^{\mathsf T}$
and $T_p$ be its principal cofactor at $p$. Expand that minor by
multilinearity in the rows. Each term chooses one reverse arc from
each $q\ne p$ with multiplicity, contributing the row $e_q-e_r$
for a chosen arc $q\to r$, with column $p$ removed. A cycle gives
dependent rows. Otherwise all vertices reach $p$ and ordering by
distance to $p$ gives a triangular matrix with determinant one.
Hence $T_p$ counts trees directed toward $p$ in the reverse graph and
is positive. Since $L$ has zero row sums and rank $|S|-1$, each column
of its adjugate is constant. The adjugate identity gives
$T^{\mathsf T} L=0$, proving (1) for $w_p=T_p/\gcd_r T_r$ and
uniqueness up to scale.

Define the height $x_p=p^{1/w_p}$. Heights are distinct by unique
factorization. At any ordinary $p$,

$$
\prod_q x_q^{M_{pq}w_q}=G_p>p^{a_p}=x_p^{a_p w_p}.
$$

By (1) some target has larger height. Thus $E$ has the maximum height.
We also use, for any odd prime $r$ and integer $b\ge1$,

$$
I(r^b)=\frac{\sigma(r^b)}{r^b}
<\frac{r}{r-1}<1+\frac2r. \tag{2}
$$

In particular a product of $b$ odd blocks all at least $r+2$ exceeds
$\sigma(r^b)$.

## 2. The local theorem

**Theorem.** Let $m$ be any occurring weight. Write $p$ for the least
prime of weight $m$ and $z$ for the least prime of weight $2m$ if it
exists. Some target $q$ of $p$ or of $z$ satisfies at least one of the
following.

- Its weight is outside $\{2m,m,m/2,m/4,\ldots\}$.
- Its weight is smaller than $m$ and $x_q<x_p$.

Consequently some target leaves $\{m,2m\}$. If $p$ has the globally
least height, only the first alternative is possible.

**Proof.** Suppose both alternatives fail for all the indicated targets.
In each of the two rows separately, we may bundle the targets of
weight less than $m$ into blocks of weight exactly $m$. Indeed their
total weight is an integer multiple of $m$ by (1). Start at the
smallest dyadic weight present and pair equal weights, carrying upward.
There must be an even number at each level below $m$ since all higher
weights are multiples of twice that weight. Each such block has odd
product strictly greater than $p$, by the height hypothesis and
distinctness, hence at least $p+2$. Count individual targets of weight
$m$ as blocks too. A block of weight $m$ therefore equals $p$ or is at
least $p+2$, and it can equal $p$ only as the single target $p$.

**Locating the two representatives.** If $z$ is absent, the row at
$p$ has $a_p$ blocks of size at least $p+2$ since $M_{pp}=0$.
This contradicts (2), even if the row also contains a factor two.
If $z<p^2$, the row at $z$ has an even number of weight-$m$ blocks.
Pair them arbitrarily. Each pair has product at least $p^2\ge z+2$.
Each weight-$2m$ target is also at least $z+2$, since $M_{zz}=0$.
There are $a_z$ resulting blocks, contradicting (2) again.
Thus $z>p^2$, so $x_z>x_p$ and $p$ is ordinary.

In the row at $p$ each weight-$2m$ target exceeds $p^2$. Even one
weight-$m$ block would give $I(p^{a_p})\ge 1+2/p$, which violates
(2). Thus $a_p=2k$ and all targets are individual primes of weight
$2m$, say $p^2+h_i$ for $1\le i\le k$, with each $h_i$ positive
and even.

**First parity constraint.** Put $s=\sum_i h_i$. From

$$
\prod_{i=1}^k(1+h_i/p^2)=I(p^{2k})
$$

we obtain

$$
p-\tfrac12 < p^2\log(1+1/p) \le p^2\log I(p^{2k})
\le s < \frac{p^2}{p-1}=p+1+\frac1{p-1}.
$$

Here $u-u^2/2<\log(1+u)<u$ for $u>0$ gives the lower estimates,
and keeping the linear terms in the product gives the upper estimate.
Evenness forces $s=p+1$. If $k\ge2$, keeping the quadratic terms
also gives

$$
2(p-1)\le h_1(s-h_1)\le \sum_{i<j}h_i h_j
< p^4\left(\frac p{p-1}-1-\frac{p+1}{p^2}\right)
=\frac{p^2}{p-1}.
$$

This fails for $p\ge5$. At $p=3$ the only $k\ge2$ option has
$k=2$ and $h_1=h_2=2$, giving $G_3=11^2$. Then $9<z\le11$,
so $z=11$. This prime is ordinary since $11+1$ would divide
$G_{11}$ for odd $a_{11}$, supplying two factors of two.
For even $a_{11}$, $G_{11}\equiv1\pmod3$. Thus no weight-$m$
block at $z$ equals $3$. Pairing such blocks gives products at least
$25$, and every other target is at least $13$, contradicting (2).

It follows that $a_p=2$ and $G_p=y=p^2+p+1$ is a single prime
of weight $2m$. In particular $p^2<z\le y$.

**The row at $z$.** If $z=E$, maximal height excludes every other
weight-$2m$ prime, so $z=y$. Each weight-$m$ block has product at
most $\sqrt z<p+2$, hence equals $p$. The total demand for $p$ in
all rows is $a_p=2$. Thus $2a_z\le2$, forcing $a_z=1$ and
$G_z=z+1=2p^2$. This would require $p^2-p-2=0$, impossible for
odd $p\ge3$.

So $z$ is ordinary. Among its even number of weight-$m$ blocks at
most two equal $p$. If those copies can each be paired with a larger
block, every pair has product at least $p(p+2)\ge z+2$, and each
weight-$2m$ target is at least $z+2$. This contradicts (2). The only
way such a pairing can fail is if the entire list of weight-$m$ blocks
is $p,p$.

**Second parity constraint.** Put $b=a_z$, $h=z-p^2$ and write the
remaining $b-1$ targets as $z+d_j$ with $d_j\ge2$ even.
For $D=\sum_j d_j$ we have

$$
\prod_{j=1}^{b-1}(1+d_j/z)=\frac z{p^2} I(z^b).
$$

The log bound $\log(1+u)>u/(1+u)$ for $u>0$ and the linear terms
give

$$
h<z\log(z/p^2)<D
<z\left(\frac{z^2}{p^2(z-1)}-1\right)
=h+1+\frac{h^2+h+1+1/(z-1)}{p^2}.
$$

If $h\le p-1$ the upper bound is less than $h+2$. There is no
even integer in this open interval. Since $h$ is even and $h\le p+1$,
we must have $h=p+1$.

Now $z=1+pu$ for $u=p+1$. Since $b$ is even,

$$
0\equiv G_z\equiv (b+1)(1+pu\,b/2)\pmod{p^2}
$$

by binomial expansion and the two copies of $p$. The second factor
is a unit modulo $p^2$, so $b+1\ge p^2$. This forces
$D\ge2(b-1)\ge2(p^2-2)$, while the same upper bound at $h=p+1$
gives $D<p+5$. The bounds contradict each other for all $p\ge3$.
This proves the theorem.

## 3. Which exponents can occur at a height minimum?

Here is a second local restriction, independent of the two-class
hypothesis. Suppose $p$ is ordinary and **every target has greater
height than $p$**, as at the global minimum. Reduce each target ratio
$w_q/w_p=u_q/n_q$ to lowest terms. Let $A$ be the least common
multiple of the denominators $n_q$.

**Proposition.** If $p^{1/A}\ge p/(p-1)$, then $a_p+1$ is a prime
power $\ell^t$. For every $1\le j\le t$, put $L=\ell^{j-1}$ and
$C_j=1+p^L+\cdots+p^{(\ell-1)L}$. Every prime $q\mid C_j$ satisfies

$$
                 p^L < n_q p^{u_q}.                                  \tag{3}
$$

In particular, if all target weights are
multiples of $w_p$, the hypothesis is automatic and every target in
$C_j$ has $w_q/w_p>L$. If all targets have the same integer ratio
$k$, then $a_p+1$ is prime and congruent to one modulo $k$.

**Proof.** For each $B\mid G_p$ set $e(B)=\sum_q v_q(B)w_q/w_p$.
It lies in $A^{-1}\mathbb Z$. Each target satisfies $q>p^{u_q/n_q}$.
Applying this to $B$ and its complement and using (1) gives

$$
         1\le B/p^{e(B)}\le I(p^{a_p})<p/(p-1).
$$

Thus whenever $p^d\le B<p^d p/(p-1)$ for an integer $d$, we have
$e(B)=d$. Two different points of the exponent lattice are separated
by at least $1/A$, which would scale the value by at least $p/(p-1)$.

If two distinct primes $r,s$ divide $a_p+1$, the geometric sums of
lengths $r,s$ both divide $G_p$ and are coprime. Indeed a common
prime would divide $p-1$ by the two orders, and then divide both
lengths. Their respective $e$ values are $r-1$ and $s-1$. Their
product is a divisor whose ratio to $p$ raised to its $e$ value is
at least $(1+1/p)^2>p/(p-1)$, a contradiction.

Hence $a_p+1=\ell^t$. For $C_j$ as above, $e(C_j)=(\ell-1)L$.
If $q\mid C_j$, odd parity and the height inequality give

$$
1+2/p^{u_q}\le q^{n_q}/p^{u_q}
\le \left(C_j/p^{(\ell-1)L}\right)^{n_q}
< (1-p^{-L})^{-n_q}.
$$

If $p^L\ge n_q p^{u_q}$, Bernoulli's inequality gives
$(1-p^{-L})^{n_q}\ge1-n_q p^{-L}\ge1-p^{-u_q}$, contradicting
(2) applied to the odd base $p^{u_q}$ via
$(1-p^{-u_q})^{-1}<1+2/p^{u_q}$. This proves (3).
For a common integer ratio $k$ we have $k\mid e(C_1)=\ell-1$.
A second layer would require $k>\ell$, which is impossible.

In particular, at a global height minimum of weight one, either
$a_p+1$ is prime or the weights must grow to at least
$1+\ell^{t-1}$. No other exponent patterns are possible there.

## 4. Consequences and scope

Taking $m$ to be the smallest weight shows
$\max_p T_p\ge3\gcd_p T_p$. More locally, every pair of occurring
classes $m,2m$ requires an outgoing edge from one of its two least
primes to a third class. A single occurring class is impossible by
the same argument. These necessary conditions do not exclude three
or more classes or even a pair with ratio other than two.

The primitive weights and height ordering are developed in
[Integer weights in the prime divisor graph](https://github.com/jacobalansussman/mathslop/blob/cfe5b5e86200ba51ec1d41895a6f2c9e7360adc8/papers/odd-perfect-numbers/05-Harmonic/Weights.md).
The [earlier small-weight analysis](https://github.com/jacobalansussman/mathslop/blob/cfe5b5e86200ba51ec1d41895a6f2c9e7360adc8/papers/odd-perfect-numbers/05-Harmonic/Four.md)
covers a restricted exponent pattern. The argument here concerns
which weights can occur in two particular rows and allows unbounded
exponents. It is a conditional exclusion, with no claim of priority
or a solution of the odd perfect number problem.

Run `python3 -B check.py` in this directory for independent finite
checks of the cofactor convention, the parity estimates, the small
exception, the endpoint congruence and the exponent restrictions. The proof above supplies the
unbounded argument.
