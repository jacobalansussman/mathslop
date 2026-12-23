# Fixed-congruence blindness at the label-three even terminal

**FM36 · 23 December 2026 · Jacob A. Sussman’s odd-perfect-number project**  
AI-assisted proof draft for independent review · accompanying checker: verify_FM36_20261223.py

## Result and scope

FM35 proved that odd-exponent internal canonical edges form a DAG. Hence a
failure of the square-numerator condition must eventually terminate at a row
whose target crosses the canonical cut or whose active exponent is even.
This note tests the second escape at the smallest Fermat label.

Let the label-\(3\) canonical row be

\[
\sigma(x^2)=x^2+x+1=3z^{2k},                            \tag{1}
\]

where \(x,z\) are intended to be odd primes and \(k\ge1\). Put \(y=z^k\).
Then

\[
x^2+x+1=3y^2.                                           \tag{2}
\]

Incoming odd canonical cancellation forces large congruences
\(x\equiv1\pmod M\); for example, one odd incoming label \(f\) gives
\(M=3f(f-1)\) by FM35.

The new unconditional theorem is:

> **Fixed-congruence blindness theorem.** For every integer \(M\ge1\), equation
> (2) has infinitely many positive integer solutions satisfying
> \[
> x\equiv y\equiv1\pmod M.
> \]

Thus no argument retaining only a fixed finite modulus on \(x\) can eliminate
the even label-\(3\) terminal. This does **not** produce a canonical OPN row:
the constructed \(x\) need not be prime and \(y\) need not be a prime power.
It proves that primality, prime-power structure, primitive divisors, or an
archimedean height invariant is essential. No claim of priority, formal
verification, or an OPN solution is made.

## 1. Pell conversion

Set

\[
X=2x+1.
\]

Equation (2) becomes

\[
\boxed{X^2-12y^2=-3.}                                   \tag{3}
\]

The trivial positive solution \((x,y)=(1,1)\) corresponds to
\((X,y)=(3,1)\). Multiplication by the norm-one unit

\[
97+28\sqrt{12}
\]

gives the integral recurrence

\[
\binom{X_{n+1}}{y_{n+1}}
=
A\binom{X_n}{y_n},
\qquad
A=
\begin{pmatrix}
97&336\\
28&97
\end{pmatrix}.                                          \tag{4}
\]

The determinant is

\[
\det A=97^2-336\cdot28=1,
\]

and direct expansion shows that \(A\) preserves \(X^2-12y^2\).
Starting from \((3,1)\), every \(X_n\) and \(y_n\) is positive and odd, so

\[
x_n=\frac{X_n-1}{2}
\]

is a positive integer satisfying (2). The sequence is strictly increasing.

## 2. Return modulo every fixed modulus

Fix \(M\ge1\). Since \(\det A=1\), the reduction of \(A\) is an element of
the finite group

\[
\operatorname{GL}_2(\mathbb Z/2M\mathbb Z).
\]

It therefore has finite order: for some \(T\ge1\),

\[
A^T\equiv I\pmod{2M}.                                   \tag{5}
\]

For every \(j\ge1\),

\[
\binom{X_{jT}}{y_{jT}}
=A^{jT}\binom31
\equiv\binom31\pmod{2M}.                                \tag{6}
\]

Consequently

\[
X_{jT}\equiv3\pmod{2M},\qquad y_{jT}\equiv1\pmod M,
\]

and hence

\[
\boxed{x_{jT}\equiv y_{jT}\equiv1\pmod M.}               \tag{7}
\]

Strict growth makes these solutions distinct, proving the theorem.

This also handles any finite collection of divisibility conditions
\(M_i\mid x-1\): replace them by their least common multiple. Therefore
recursively adding finitely many congruence coordinates cannot by itself
close this terminal branch.

## 3. Concrete fan-in modulus \(M=60\)

The smallest bad incoming label for a label-\(3\) target is \(f=5\). FM35
then gives

\[
3\cdot5\cdot(5-1)=60\mid x-1.                           \tag{8}
\]

The Pell orbit contains the residue cycle

\[
x_n\bmod60:\quad 1,\ 13,\ 37,\ 1,\ldots
\]

at the appropriate odd-source subsequence, and in particular infinitely many
solutions with \(x\equiv1\pmod{60}\). The first nontrivial one is

\[
x=11\,798\,281,\qquad y=6\,811\,741,
\]

for which

\[
x^2+x+1=3y^2,\qquad x\equiv y\equiv1\pmod{60}.           \tag{9}
\]

Here \(x=11\cdot877\cdot1223\), so it is not a canonical source prime. A
later return has prime \(x=86\,136\,917\,171\,761\), but

\[
y=181\cdot274\,757\,858\,101,
\]

so \(y\) is not a prime power. These examples show precisely where the
integer Pell orbit escapes the OPN requirements.

## 4. The surviving arithmetic conjecture

The natural terminal statement is no longer a congruence conjecture:

> **Prime-power Pell terminal conjecture.** If \(f\ne3\) is a Fermat prime,
> there are no odd primes \(x,z\) and \(k\ge1\) satisfying
> \[
> x^2+x+1=3z^{2k},\qquad 3f(f-1)\mid x-1.                \tag{10}
> \]

For \(f=5\), the checker enumerates the first 300 Pell iterates and finds
three nontrivial indices with both \(60\mid x-1\) and prime \(x\); none has
\(y\) a prime power. This is only a finite experiment and is not evidence
for all indices.

Conjecture (10), if proved for every Fermat \(f\), would eliminate the
label-\(3\) even terminal whenever its odd collision has an incoming
canonical label. It would not by itself handle higher terminal labels or a
terminal fed only through noncanonical rows.

## 5. Recursive-ATG interpretation

The collision parity and fan-in modulus are valid invariant coordinates, but
the Pell recurrence acts invertibly on every finite residue representation.
Its orbit therefore returns to the starting residue class. In representation
language, finite congruence projection is **recurrent rather than
separating** on this obstruction.

The next recursive lift must add a coordinate not preserved by this finite
recurrence:

1. a primitive-prime-divisor count in the Lucas/Pell sequence;
2. a prime-power rank measuring how many distinct primes divide \(y_n\);
3. an archimedean height coupled to the exact target capacity; or
4. a joint coordinate combining primality of \(x_n\) with factorization of
   \(y_n\).

Merely increasing the modulus, even using the full FM35 product, cannot work.

## 6. Independent input and verification boundary

The newest Gemini handoffs through Milestone 870 were checked as optional
input. Milestone 850 reports a Tier-B terminal-capacity charging theorem for
odd edges, and later milestones develop slack-specific size walls. The
post-module-29 files remain described there as statically audited rather than
remotely compiled Lean. The fixed-congruence blindness theorem above is
independent and concerns the even terminal not removed by odd-edge charging.
No claimed numerical size wall is used.

The accompanying checker:

- verifies the quadratic-form invariance of (4);
- verifies the first 1,000 recurrence solutions exactly;
- computes modular return orders for the fan-in moduli \(60\), \(816\), and
  \(197\,376\);
- checks the exact examples and factorizations in Section 3;
- using SymPy, scans the first 300 iterates in the \(M=60\) return class for
  simultaneous prime \(x\) and prime-power \(y\).

The computations are finite exact checks, not formal verification. The
arbitrary-\(M\) theorem is the elementary finite-group argument in Section 2.

## Reproduction

Run

    python3 -B verify_FM36_20261223.py

with Python 3.10 or later and SymPy.
