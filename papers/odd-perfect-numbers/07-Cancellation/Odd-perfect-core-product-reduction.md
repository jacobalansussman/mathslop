# Core-product reduction for deficient exponent-two squares

> **Correction.** Read the [correction](Odd-perfect-core-counterexamples.md) before using this argument. Equations (6) and (8) fail in general. Estimate (3) survives.

Research note · 20 December 2026 · For independent review

## 1. Scope and status

Let \(S\) be a finite set of odd primes,

\[
 r=\prod_{p\in S}p,\qquad m=r^2,
\]

and suppose that \(m\) is deficient.  Put \(B(t)=t^2+t+1\) and

\[
 E_p=\sum_{t\in S}v_p(B(t)).
\]

As before, partition \(S\) into \(S_0,S_1,S_2\) according as \(E_p\) is
zero, one, or at least two, and write \(Q_i=\prod_{p\in S_i}p\).  Then

\[
 \frac{m/\operatorname{rad}(m)}{D(m)^3}
 =\frac{Q_2}{Q_0^5Q_1^2}. \tag{1}
\]

This note identifies the exact part of \(S_2\) not automatically controlled
by deficiency.  It proves an unconditional reduction to a single core
product.  A natural conjectural bound on that product would establish the
cubic denominator inequality with constant 2 for every exponent-two square.

The core-product conjecture remains open.  The note does not cover higher
even exponents, prove the full denominator conjecture, or exclude odd perfect
numbers.  No novelty claim is made.

## 2. The internally complete core

For \(p\in S_2\), define its incoming valuation from completely cancelled
vertices alone by

\[
 C_p=\sum_{t\in S_2}v_p(B(t)).
\]

Let

\[
 T=\{p\in S_2:C_p\ge2\},\qquad
 R=\prod_{p\in T}p. \tag{2}
\]

Thus \(T\) consists of the primes which are already completely cancelled
inside the induced \(S_2\) network.  Every prime in \(S_2\setminus T\) still
requires at least one unit from the denominator-bearing boundary
\(S_0\cup S_1\).

## 3. Unconditional core-product inequality

**Theorem.**  For every deficient exponent-two square as above,

\[
 \boxed{
 \frac{m/\operatorname{rad}(m)}{D(m)^3}
 <\frac{2R}{Q_0^3}.} \tag{3}
\]

**Proof.**  If \(p\in S_2\setminus T\), then \(C_p\le1\), whereas its total
incoming valuation is at least two.  It therefore receives at least one unit
from a source in \(S_0\cup S_1\).  Multiplying those required boundary units
gives

\[
 \frac{Q_2}{R}
 \le
 \prod_{t\in S_0\cup S_1}
 \prod_{p\in S_2\setminus T}p^{v_p(B(t))}
 \le\prod_{t\in S_0\cup S_1}B(t). \tag{4}
\]

Since \(m\) is deficient,

\[
 \prod_{t\in S}\frac{B(t)}{t^2}<2.
\]

Every factor is greater than one, so the same strict bound holds for the
subproduct over \(S_0\cup S_1\).  Hence

\[
 \prod_{t\in S_0\cup S_1}B(t)
 <2(Q_0Q_1)^2. \tag{5}
\]

Combining (4) and (5), and then using (1), yields

\[
 \frac{Q_2}{Q_0^5Q_1^2}
 <\frac{2R}{Q_0^3}.
\]

This proves (3).

## 4. A natural sufficient conjecture

The strongest simple form suggested by the data is

**Core-boundary conjecture.**  For every deficient exponent-two square,

\[
 \boxed{R\le Q_0^3.} \tag{6}
\]

Together with (3), this would give

\[
 m<2\operatorname{rad}(m)D(m)^3. \tag{7}
\]

For the original target constant \(10^{16}\), vastly less is needed.  It is
enough to prove

\[
 \boxed{R\le5\cdot10^{15}Q_0^3.} \tag{8}
\]

Thus a counterexample to the requested denominator bound in the exponent-two
case must contain an internally self-supporting cancelled core whose prime
product exceeds the uncancelled boundary cube by more than fifteen decimal
orders of magnitude.

This is a substantially weaker target than controlling every cancellation
edge.  It is also independent of Ore's harmonic-divisor conjecture: it is a
finite-prime-network assertion tailored to the denominator.

Special cases already proved:

- If \(T\) is empty, (3) immediately gives a constant-2 bound.
- If the induced graph on \(S_2\) has no edges, then the earlier boundary
  theorem gives the stronger constant-one bound.
- A mutual prime two-cycle contributes only one unit in each direction, so
  the two-cycle by itself creates no member of \(T\).

## 5. Exact finite audit

The checker enumerates all 4,052,874 odd squarefree roots \(r\le10^7\).
Among them, 4,023,515 give deficient squares.

For all squarefree roots:

- 4,052,307 have \(T=\varnothing\);
- only 567 have a nonempty internally complete core.

Among the deficient roots, only 383 have \(T\ne\varnothing\).  None violates
(6).  The largest observed value of \(R/Q_0^3\) with nonempty \(T\) is

\[
 \frac{3\cdot13}{47^3}
 =\frac{39}{103823}
 \approx0.0003756393, \tag{9}
\]

at

\[
 r=3\cdot13\cdot47\cdot61=111813.
\]

Here

\[
 S_0=\{47\},\quad S_2=\{3,13,61\},\quad T=\{3,13\}.
\]

The observed value is more than three orders of magnitude below the proposed
bound (6), and roughly nineteen orders below the weak sufficient condition
(8).  This is finite evidence only.

## 6. Remaining proof obligation

The squarefree denominator problem is reduced to proving that an internally
complete core cannot be enormous relative to primes receiving no
cancellation.  The residue-class boundary theorem is relevant: every prime
congruent to 2 modulo 3 belongs to \(S_0\), and complete cancellation of the
largest prime produces such an uncancellable source.  What is still missing
is a global charging rule showing that repeated reuse of \(S_2\) sources
cannot make \(R/Q_0^3\) grow without bound.

Run

```text
python3 -B verify_core_product.py
```

All comparisons are exact integer comparisons.
