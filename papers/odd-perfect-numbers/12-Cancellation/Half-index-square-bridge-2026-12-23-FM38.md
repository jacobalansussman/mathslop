# The half-index square bridge at the prime-index Pell terminal

**FM38 · 23 December 2026 · Jacob A. Sussman’s odd-perfect-number project**  
AI-assisted proof draft for independent review · accompanying checker: `verify_FM38_20261223.py`

## Result and purpose

FM37 reduced the canonical label-three even terminal to a simultaneous-prime
problem on the Pell orbit

\[
A_m+B_m\sqrt3=(2+\sqrt3)^m,qquad
z_m=\frac{A_m}{2},\qquad x_m=\frac{3B_m-1}{2}.          \tag{1}
\]

For the first incoming canonical label \(f=5\), the surviving index must be
a prime \(p\equiv1\pmod {12}\).  FM36 showed that fixed congruence data is
recurrent and cannot separate this orbit.  This note retains the next
recursive level—the half-index \(n=(m-1)/2\)—and obtains an exact joint
factorization.

> **Half-index factorization theorem.** For every \(n\ge0\), with
> \(m=2n+1\),
> \[
> \boxed{x_m-1=3B_nA_{n+1},\qquad
>        z_m-1=3B_nB_{n+1}.}                           \tag{2}
> \]
> Consequently
> \[
> \boxed{\gcd(x_m-1,z_m-1)=3B_n}                       \tag{3}
> \]
> and
> \[
> \boxed{2z_m-x_m-1=3B_n^2.}                           \tag{4}
> \]

Thus the whole product of primes shared by the two predecessor gaps is not
uncontrolled: it is exactly one half-index Pell coordinate.  The two
remaining cofactors are the coprime adjacent coordinates
\(A_{n+1},B_{n+1}\).

For a prime index \(p\equiv1\pmod {12}\), one further has

\[
p\mid B_{(p-1)/2}.                                     \tag{5}
\]

Writing \(n=(p-1)/2\), this gives the forced square quotient

\[
\boxed{
\frac{2z_p-x_p-1}{3p^2}
=\left(\frac{B_n}{p}\right)^2.}                        \tag{6}
\]

These are unconditional identities.  They do not prove that \(x_p,z_p\)
cannot both be prime and do not solve the odd-perfect-number problem.  No
claim of priority or formal verification is made.

## 1. Proof of the half-index factorization

Write \(a=A_n\), \(b=B_n\).  Squaring and then multiplying by
\(2+\sqrt3\) gives

\[
(2+\sqrt3)^{2n+1}
=(2+\sqrt3)(a+b\sqrt3)^2.
\]

Using \(a^2-3b^2=1\), comparison of coefficients yields

\[
A_{2n+1}=2+12b^2+6ab,qquad
B_{2n+1}=1+6b^2+4ab.                                  \tag{7}
\]

The one-step recurrence is

\[
A_{n+1}=2a+3b,qquad B_{n+1}=a+2b.                     \tag{8}
\]

Substitution into (1) now gives

\[
z_{2n+1}-1=6b^2+3ab=3bB_{n+1},
\]

and

\[
x_{2n+1}-1=9b^2+6ab=3bA_{n+1},
\]

proving (2).  Any common divisor of \(A_{n+1}\) and \(B_{n+1}\) divides

\[
A_{n+1}^2-3B_{n+1}^2=1,
\]

so these adjacent coordinates are coprime.  Equation (3) follows exactly.
Finally,

\[
2B_{n+1}-A_{n+1}=b,
\]

and subtracting the two formulas in (2) gives (4).

## 2. Prime-index Frobenius lift

Let \(p\equiv1\pmod {12}\) be prime and put \(n=(p-1)/2\).  Since
\((3/p)=1\), choose \(r\in\mathbb F_p\) with \(r^2=3\).  The element

\[
u=2+r
\]

is nonzero and has inverse \(2-r\).  Euler's criterion in
\(\mathbb F_p^\times\) gives

\[
u^n\in\{1,-1\}.
\]

But

\[
u^n=A_n+B_nr.
\]

Comparing with its inverse power gives \(2B_nr=0\), hence (5).  Equations
(2)--(4) now imply

\[
x_p\equiv z_p\equiv1\pmod p,
\qquad
p^2\mid 2z_p-x_p-1,                                   \tag{9}
\]

and the exact square identity (6).

There is also exact valuation retention.  From \(p\mid B_n\) and
\(A_n^2-3B_n^2=1\), one has \(A_n\equiv\pm1\pmod p\).  Therefore

\[
A_{n+1}\equiv\pm2\not\equiv0\pmod p,qquad
B_{n+1}\equiv\pm1\not\equiv0\pmod p.
\]

Using (2),

\[
\boxed{v_p(x_p-1)=v_p(z_p-1)=v_p(B_n).}                \tag{10}
\]

This preserves the full integer valuation, including a possible
Pell-Wieferich lift \(p^2\mid B_n\); no change of field or linear relaxation
is used in the conclusion.

## 3. Size and representation geometry

The common factor

\[
G_m=\gcd(x_m-1,z_m-1)=3B_{(m-1)/2}                    \tag{11}
\]

has square-root scale.  From the Binet formulas,

\[
\frac{G_m}{\sqrt{x_m}}\longrightarrow
\frac{3^{1/4}}{\sqrt{2+\sqrt3}},
\qquad
\frac{G_m}{\sqrt{z_m}}\longrightarrow
\frac{\sqrt3}{\sqrt{2+\sqrt3}}.                       \tag{12}
\]

Numerically these limits are about \(0.681\) and \(0.897\).  Hence the
shared factor is neither a bounded congruence artifact nor a negligible
tail: it carries a constant fraction of square-root height in both prime
predecessors.

In recursive-ATG language, (2) is a lossless change of proof tree.  The
fixed-modulus representation from FM36 forgets where a returning residue
came from.  The half-index representation decomposes both gaps into a common
span \(3B_n\) and two coprime transverse coordinates
\((A_{n+1},B_{n+1})\).  Separate linear summaries would see divisibility of
each gap but miss that the shared factor is exactly the same and maximal.

This answers one part of the open cofactor question for this terminal: the
joint constraint that must be retained is the half-index coordinate, not a
larger finite list of residue classes.

## 4. What this does and does not separate

The remaining conjecture can now be written in the exact half-index form:

> **Half-index prime-pair exclusion.** If \(p\equiv1\pmod {12}\) is prime,
> \(n=(p-1)/2\), and \(p\mid B_n\), then
> \[
> 1+3B_nA_{n+1},\qquad 1+3B_nB_{n+1}
> \]
> are not both prime.

This is equivalent to FM37's prime-index simultaneous-primality conjecture.
The new form exposes the exact common span and may admit a two-dimensional
sieve, primitive-divisor argument, or a reciprocity obstruction on the two
coprime transverse coordinates.

It is not yet a contradiction.  Primes can individually be one more than a
large product, and (2) by itself does not force either product-plus-one to be
composite.  A finite trial-factor experiment also warns against pretending
that a small covering set has already appeared: among the 159 prime indices
\(p\le5000\), \(p\equiv1\pmod {12}\), 32 pairs have neither coordinate
divisible by a prime below \(100000\).  This bounded computation neither
proves nor disproves a covering theorem with larger factors.

Even a proof of the exclusion conjecture would close only the \(f=5\)-fed
label-three even terminal.  Higher labels, cross-cut targets,
noncanonical-only fan-in, and unrestricted cofactor capacity elsewhere in a
hypothetical OPN remain open.

## 5. Independent input and verification boundary

Gemini Milestones 930 and 935 were reviewed as optional independent input.
Milestone 930 reports a Tier-B Lean encoding of FM37's elementary prime-index
and mod-120 results, while explicitly leaving Nagell's exponent collapse
unformalized.  Milestone 935 reports additional bounded-size, bounded-slack
case reductions.  Its own accounting says only modules 1--29 are remotely
compiled and modules 30--935 are statically audited; the general OPN problem,
unbounded slack, and unbounded size remain open.  None of those draft claims
is used in the proof above.

The accompanying checker:

- verifies (2)--(4) and the exact gcd for the first 1,000 half-indices;
- verifies (5), (6), and (10) for every prime
  \(p\le5000\), \(p\equiv1\pmod {12}\);
- checks the stated square-root ratios numerically; and
- performs the bounded small-factor experiment in Section 4.

These are finite exact checks supporting the elementary proof, not formal
verification or a proof of the prime-pair exclusion.

## Reproduction

Run

    python3 -B verify_FM38_20261223.py

with Python 3.10 or later and SymPy.
