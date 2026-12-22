# Composite square-kernel exponents collapse to even prime powers

22 December 2026 · CK7 · Research draft for independent review

## Result and status

Continue from SR6.  Thus a hypothetical odd perfect number has a singleton
regular root $r$, Euler exponent one, and exact equations

$$
\sigma(r^a)=qX^2,\qquad {q+1\over2}=r^bY^2,
\tag{1}
$$

where $a$ is positive and even, $r,q$ are distinct odd primes, and
$q\nmid X$.  Put $n=a+1$.

The new exponent-shape theorem is:

$$
\boxed{
n\text{ is prime, or }n=P^{2e}\text{ for an odd prime }P, e\ge1,
\text{ with }P\mid r-1.
}
\tag{2}
$$

In the composite case, define the normalized cyclotomic layers

$$
F_j={\Phi_{P^j}(r)\over P}\qquad(1\le j\le2e).
\tag{3}
$$

Then the $F_j$ are pairwise coprime, none is divisible by $P$, and

$$
\boxed{\prod_{j=1}^{2e}F_j=qZ^2,\qquad q\nmid Z.}
\tag{4}
$$

Consequently exactly one normalized layer is $q$ times a square and every
other layer is a square.  This is a uniform cancellation statement: regardless
of the number or sizes of the layers, only one layer is allowed to carry any
odd valuation, and it carries only the Euler prime.

The proof is exponent-unbounded.  It uses the square case of the classical
Nagell--Ljunggren theorem and two exact factorizations.  It does not prove that
odd perfect numbers do not exist, and no novelty or Lean-verification claim is
made.

## 1. Why $q\nmid X$

In the exact forest, $q^1$ is the Euler child of the root.  The other child
components are powers of distinct regular primes.  Therefore the factor $X^2$
in (1) is the product of those regular child components, and

$$
\gcd(q,X)=1.
\tag{5}
$$

This exact exponent-one fact is stronger than merely saying that $q$ is the
squarefree kernel of $\sigma(r^a)$.

## 2. Crossing at the largest prime of the exponent

Let $P$ be the largest prime divisor of $n$, write $n=Ph$, and set

$$
A={r^P-1\over r-1},
\qquad
B={r^{Ph}-1\over r^P-1}.
$$

Then $AB=\sigma(r^a)$.  Since $r^P\equiv1\pmod A$,

$$
\boxed{\gcd(A,B)=\gcd(A,h).}
\tag{6}
$$

Suppose a prime $\ell\mid\gcd(A,h)$.  If $\ell\ne P$, then
$r\not\equiv1\pmod\ell$, because otherwise
$A\equiv P\pmod\ell$.  Hence the order of $r$ modulo $\ell$ is exactly
$P$, so $P\mid\ell-1$ and $\ell>P$.  This is impossible because
$\ell\mid h$ and $P$ is the largest prime divisor of $n$.

For $\ell=P$, Fermat's theorem gives

$$
P\mid A\quad\Longleftrightarrow\quad r\equiv1\pmod P.
$$

Moreover, in that case $v_P(A)=1$.  Therefore

$$
\gcd(A,B)>1
\quad\Longleftrightarrow\quad
P^2\mid n\text{ and }r\equiv1\pmod P,
\tag{7}
$$

and the common span is then exactly $P$.

This is the recursive-crossing step: the apparent common factor of two large
geometric blocks is reduced to one explicit exponent prime.

## 3. The coprime composite branch is impossible

Assume $n$ is composite and the factors in (6) are coprime.  Since
$AB=qX^2$, $q\nmid X$, and $A,B$ are coprime, one of $A,B$ must be a
square.

The factor $B$ is a geometric sum of odd length $h>1$ and base $r^P>7$,
so the square case of Nagell--Ljunggren says it is not square.  The same theorem
says that $A$ can be square only in the odd-length exception

$$
(r,P)=(3,5),\qquad A=11^2.
\tag{8}
$$

It remains to eliminate (8).  Since 5 is the largest prime divisor of $n$,
write

$$
h=5^u3^s.
$$

Put $R=3^5=243$.  If $h$ is composite, split

$$
{R^h-1\over R-1}
=
{R^L-1\over R-1}
{R^h-1\over R^L-1},
$$

where $L$ is the largest prime divisor of $h$.  The two factors are
coprime: modulo 3 the first is 1, and when $L=5$ it is also
$1+3+3^2+3^3+3^4=121\equiv1\pmod5$.  Both factors are nonsquares by
Nagell--Ljunggren, contradicting their product being $q$ times a square.

The only remaining values are prime $h=3,5$, and direct exact factorization
gives

$$
{243^3-1\over242}=59293=13\cdot4561,
$$

$$
{243^5-1\over242}=3501192601=8951\cdot391151.
$$

All four displayed factors are prime and distinct, so neither number is a
prime times a square.  Thus the coprime composite branch is impossible.  By
(7), every composite solution must satisfy

$$
P^2\mid n,\qquad P\mid r-1.
\tag{9}
$$

## 4. Recursing removes all smaller exponent primes

Write

$$
n=P^t m,\qquad t\ge2,\qquad \gcd(P,m)=1.
$$

Suppose $m>1$.  Factor in the other order:

$$
\sigma(r^{n-1})
=
{r^m-1\over r-1}
{r^{mP^t}-1\over r^m-1}
=CD.
\tag{10}
$$

As before,

$$
\gcd(C,D)=\gcd(C,P^t).
$$

But $r\equiv1\pmod P$, so $C\equiv m\pmod P$; because $P\nmid m$,
the factors in (10) are coprime.  Neither can be square.  For $C$, the only
odd-length square exception would be $(r,m)=(3,5)$, incompatible with the odd
prime $P\mid r-1$.  For $D$, the base is $r^m>7$.  This again contradicts
$CD=qX^2$.  Therefore

$$
\boxed{m=1,\qquad n=P^t.}
\tag{11}
$$

Finally, LTE and $P\mid r-1$ give

$$
v_P(\sigma(r^{P^t-1}))=v_P(P^t)=t.
$$

If $P=q$, (5) makes the right side of (1) have $q$-valuation exactly one,
contradicting $t\ge2$.  Hence $P\ne q$, and the valuation $t$ must be
even.  This proves (2).

## 5. Exact normalized-layer decomposition

Let $t=2e$.  For each $j$, LTE gives

$$
v_P(\Phi_{P^j}(r))=1,
$$

so $F_j$ in (3) is an integer not divisible by $P$.  If a prime
$\ell\ne P$ divided both $F_i$ and $F_j$ for $i<j$, the order of
$r$ modulo $\ell$ would be both $P^i$ and $P^j$, impossible.  Thus the
$F_j$ are pairwise coprime.

Since

$$
\sigma(r^{P^{2e}-1})
=P^{2e}\prod_{j=1}^{2e}F_j=qX^2,
$$

and $P\ne q$, we have $P^e\mid X$.  Dividing by $P^{2e}$ proves (4).
Pairwise coprimality then forces all but one $F_j$ to be squares and the
remaining layer to be $q$ times a square.

## 6. A necessary correction to the tempting pointwise conjecture

It is false that every normalized layer $F_j$ is nonsquare.  For example,

$$
P=3,\qquad r=313,\qquad
F_1={313^2+313+1\over3}=181^2.
$$

The base 313 is prime and $313\equiv1\pmod3$.  Two further exact prime-base
examples in the same Pell family are

$$
r=2288805793,\qquad r=86136917171761,
$$

for which $(r^2+r+1)/3$ is also a square.  Thus a proof must retain joint
layer information; discarding each layer to a separate “nonsquare” summary
loses real solutions.

For the smallest example the next layer is

$$
F_2={313^6+313^3+1\over3}
=19\cdot33967\cdot485661853,
$$

so the two-layer product has at least three odd prime labels and cannot equal
$qZ^2$.  This is exactly the kind of joint obstruction that separate linear
summaries miss.

## 7. The sharpened remaining conjecture

The natural sufficient statement is now the following restricted cyclotomic
parity-dispersion conjecture.

> **NC-PD.**  For odd primes $P,r$ with $r\equiv1\pmod P$ and every
> $e\ge1$, the squarefree kernel of
> $$
> \prod_{j=1}^{2e}{\Phi_{P^j}(r)\over P}
> $$
> is not prime.

NC-PD is strictly targeted: it need not make every layer nonsquare, and it is
compatible with the Pell examples above.  By (4), NC-PD eliminates every
composite-exponent singleton-regular-root terminal system.  The prime
$n=a+1$ branch would remain and must be attacked together with the linked
return equation in (1).

The ATG transfer is concrete here.  Largest-prime crossing selects the common
span $P$; recursion removes all smaller exponent primes; normalization then
produces pairwise-coprime invariant layers.  The exact obstruction is not rank
growth by itself but the requirement that an arbitrarily long collection of
coprime layers concentrate all odd valuation in one prime label.

## 8. A divisibility check

For odd $P$, the identity $a=P^{2e}-1$ gives $8\mid a$ immediately.

## 9. Reproduction and verification boundary

Run

```sh
python3 -B verify_composite_kernel_20261222_CK7.py
```

with Python 3.9+ and SymPy.  The checker verifies the gcd/crossing identities
over finite ranges, the two exceptional exact factorizations, normalized-layer
coprimality and product identities, the Pell counterexamples, and an exact
finite scan for prime squarefree kernels.

The checker does not prove the Nagell--Ljunggren theorem, the general forest
identities, NC-PD, or general OPN nonexistence.

## Source

Y. Bugeaud and P. Mihăilescu, “On the Nagell--Ljunggren equation,”
*Math. Scand.* 101 (2007), 177--183, Theorem NL (square case).
