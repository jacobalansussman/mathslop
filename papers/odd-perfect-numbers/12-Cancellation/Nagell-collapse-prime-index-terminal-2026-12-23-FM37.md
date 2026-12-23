# Nagell collapse and the prime-index Pell terminal

**FM37 · 23 December 2026 · Jacob A. Sussman’s odd-perfect-number project**  
AI-assisted proof draft for independent review · accompanying checker: `verify_FM37_20261223.py`

## Result and correction to FM36

FM36 isolated the label-three even terminal

\[
\sigma(x^2)=x^2+x+1=3z^{2k},                         \tag{1}
\]

with odd primes \(x,z\) and \(k\geq1\), and showed that no fixed finite
congruence enlargement can eliminate the underlying Pell orbit.  The
prime-power formulation in FM36 was unnecessarily broad.  A classical
theorem of Trygve Nagell (1921) says that the only integer solutions of

\[
X^2+X+1=3Y^n,\qquad n>2,                              \tag{2}
\]

have \(X=1\) or \(X=-2\).  Applying this published theorem with
\(n=2k\) proves:

> **Exponent-collapse corollary.** Every nontrivial prime solution of (1)
> has \(k=1\).

Thus all higher prime powers at this terminal are already impossible.  The
only surviving equation is

\[
\boxed{x^2+x+1=3z^2}.                                  \tag{3}
\]

This note then proves an elementary second reduction: if \(z\) is prime,
the Pell-orbit index is itself prime.  For the first genuine incoming
canonical label \(f=5\), the FM35 fan-in modulus further forces that prime
index to be \(1\pmod {12}\).  The remaining obstruction is therefore a
thin simultaneous-primality problem, not a prime-power problem.

Nagell's theorem is an external published input, not reproved or formally
verified here.  No claim of priority, formal verification, or resolution of
the odd-perfect-number problem is made.

## 1. Exact Pell parameterization

Multiplying (3) by four gives

\[
(2x+1)^2-12z^2=-3.
\]

The left square is divisible by \(3\), so put

\[
A=2z,\qquad B=\frac{2x+1}{3}.
\]

Then

\[
A^2-3B^2=1.                                            \tag{4}
\]

All positive solutions of (4) are parameterized by

\[
A_m+B_m\sqrt3=(2+\sqrt3)^m.                            \tag{5}
\]

The condition that \(A_m=2z\) is even is equivalent to \(m\) being odd.
Consequently every positive solution of (3) has a unique odd index \(m\)
and

\[
\boxed{z_m=\frac{A_m}{2},\qquad
       x_m=\frac{3B_m-1}{2}.}                          \tag{6}
\]

The recurrence is

\[
A_{m+1}=2A_m+3B_m,\qquad B_{m+1}=A_m+2B_m.             \tag{7}
\]

For an odd prime source \(x_m\), one also has \(m\equiv1\pmod4\).

## 2. Prime target forces prime index

Let \(T_a\) denote the Chebyshev polynomial of the first kind.  From (5),

\[
A_{ab}=T_a(A_b).                                       \tag{8}
\]

If the odd integer \(m\) is composite, write \(m=ab\) with odd
\(a,b>1\).  Since \(a\) is odd, \(T_a(U)\) is an odd polynomial with
integer coefficients and hence

\[
T_a(U)=U R_a(U),\qquad R_a(U)\in\mathbb Z[U].           \tag{9}
\]

It follows that

\[
z_m=\frac{A_m}{2}
   =\frac{A_b}{2}R_a(A_b)
   =z_b R_a(A_b).                                      \tag{10}
\]

Both factors are greater than one: \(z_b>1\), and strict growth of
\(A_n\) gives \(A_m>A_b\).  Hence \(z_m\) is composite.  We have proved:

> **Prime-index lemma.** If \(m>1\) is odd and \(z_m=A_m/2\) is prime,
> then \(m\) is prime.

This is the useful recursive-ATG transfer in this run.  The factorization of
the orbit index is not discarded: a nontrivial index decomposition
\(m=ab\) becomes an exact factorization of the target coordinate.  Target
primality therefore forbids every composite recursive branch at once.

## 3. Exact fan-in congruence becomes an index congruence

For the smallest bad incoming canonical label \(f=5\), FM35 gives

\[
60=3\cdot5\cdot(5-1)\mid x-1.                         \tag{11}
\]

On odd indices, multiplication by \((2+\sqrt3)^2=7+4\sqrt3\) acts on
\((A_m,B_m)\) modulo \(120\) with period six.  The complete residue table is

| \(m\bmod12\) | \(A_m\bmod120\) | \(B_m\bmod120\) | \(x_m\bmod60\) | \(z_m\bmod60\) |
|---:|---:|---:|---:|---:|
| 1  | 2  | 1   | 1  | 1  |
| 3  | 26 | 15  | 22 | 13 |
| 5  | 2  | 89  | 13 | 1  |
| 7  | 2  | 31  | 46 | 1  |
| 9  | 26 | 105 | 37 | 13 |
| 11 | 2  | 119 | 58 | 1  |

Therefore

\[
\boxed{x_m\equiv1\pmod{60}\iff m\equiv1\pmod{12}}  \tag{12}
\]

for every odd \(m\).  In particular, the complete surviving \(f=5\)-fed
terminal has

\[
\boxed{m\text{ prime},\quad m\equiv1\pmod{12},\quad
       x_m\text{ prime},\quad z_m\text{ prime}.}       \tag{13}
\]

The two small simultaneous-prime Pell solutions

\[
(m,x_m,z_m)=(5,313,181),\quad
(17,2\,288\,805\,793,1\,321\,442\,641)                \tag{14}
\]

lie in the residue class \(m\equiv5\pmod{12}\), so neither can satisfy the
canonical fan-in modulus (11).

## 4. Sharpened terminal conjecture

The FM36 prime-power conjecture should be replaced, for the \(f=5\)-fed
label-three terminal, by the following independently meaningful statement.

> **Prime-index simultaneous-primality conjecture.** If \(m\) is prime and
> \(m\equiv1\pmod{12}\), then the two integers
> \[
> x_m=(3B_m-1)/2,\qquad z_m=A_m/2
> \]
> are not both prime.

The checker tests all 36 prime indices \(m\le1000\) in this progression and
finds no simultaneous-prime pair.  This is a finite experiment only.  It
also finds that \(z_m\) is prime only at \(m=13\) within this range, where

\[
x_{13}=11\cdot877\cdot1223.
\]

The conjecture would eliminate the label-three even terminal fed by an odd
canonical \(f=5\) row.  It does **not** yet eliminate:

1. label-three terminals fed only by noncanonical rows;
2. the analogous even terminal at higher Fermat labels;
3. cross-cut terminals from FM35; or
4. arbitrary cofactor capacity shared outside the canonical core.

Heuristically, both coordinates have logarithmic size proportional to
\(m\), so naive simultaneous-primality probability is of order \(m^{-2}\).
Even after summing over prime \(m\equiv1\pmod{12}\), this predicts only
finitely many hits, not automatically zero hits.  A proof still needs a
uniform arithmetic separator: for example, a covering factorization,
primitive-divisor incompatibility, or a joint sieve that uses the exact
coupling between \(x_m\) and \(z_m\).  No uncontrolled product of shared
large primes has been bounded here.

## 5. Relation to newer independent work

The newest independently reviewed Gemini handoff available during this run
was Milestone 910.  It reports a universal Fermat self-isolation statement
and finite reductions for certain `slack = 1` cases, but explicitly leaves
arbitrary `slack >= 2`, positive regularity defect, and the unbounded-size
problem open.  Its post-module-29 Lean files are described as statically
audited rather than remotely compiled.  Those draft results neither prove
nor are used in (13).

The present reduction is instead a concrete representation lift suggested
by the recursive-compression program: finite residue data is recurrent and
cannot separate the Pell orbit (FM36), whereas retaining the multiplicative
index tree exposes an exact target factorization.  Applying the method to
its own obstruction shows the next missing coordinate precisely: joint
primality on prime-index leaves.

## 6. Verification boundary and references

The accompanying checker:

- verifies the Pell recurrence and conversion for the first 1,000 odd
  indices;
- verifies the complete modulo-120 period and table in Section 3;
- verifies the Chebyshev composition/divisibility identity for a finite
  test range;
- checks (14) and the factorization of \(x_{13}\); and
- performs the stated finite prime-index scan using SymPy.

It does not verify Nagell's theorem and is not a formal proof checker.

References:

1. T. Nagell, “Des équations indéterminées \(x^2+x+1=y^n\) et
   \(x^2+x+1=3y^n\),” *Norsk Mat. Forenings Skrifter*, Ser. I, no. 2
   (1921), 14 pp.
2. V. Patel, PhD thesis, University of Warwick (2017), Theorem 4.1.1,
   https://wrap.warwick.ac.uk/id/eprint/95153/1/WRAP_Theses_Patel_2017.pdf
3. MathOverflow historical discussion and references,
   https://mathoverflow.net/questions/207024/a-diophantine-equation-with-prime-powers/207084

## Reproduction

Run

    python3 -B verify_FM37_20261223.py

with Python 3.10 or later and SymPy.
