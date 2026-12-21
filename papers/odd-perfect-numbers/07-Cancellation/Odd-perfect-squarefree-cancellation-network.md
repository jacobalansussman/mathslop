# Squarefree cancellation networks for the cubic denominator bound

Research note · 20 December 2026 · For independent review

## 1. Status

This note isolates the exponent-two case of the proposed cubic denominator
bound.  It contains:

1. an exact reformulation as a weighted prime-network inequality;
2. an unconditional classification of complete cancellation of the largest
   prime; and
3. an exact finite check through root `10^7`, plus an infinite one-prime
   local-optimality calculation for the current record.

The network inequality remains conjectural.  Nothing here proves the full
denominator bound or excludes odd perfect numbers.  No novelty claim is made.

## 2. Exact network identity

Let

\[
 r=\prod_{p\in S}p
\]

be an odd squarefree integer, and put \(m=r^2\).  For \(p\in S\), define the
incoming cancellation valuation

\[
 E_p=\sum_{t\in S}v_p(t^2+t+1).
\]

There is no self-contribution because \(p\nmid p^2+p+1\).  Partition \(S\)
as

\[
 S_0=\{p:E_p=0\},\qquad S_1=\{p:E_p=1\},\qquad
 S_2=\{p:E_p\ge2\},
\]

and write \(Q_i=\prod_{p\in S_i}p\), with an empty product equal to one.
Since

\[
 D(m)=\frac{m}{\gcd(m,\sigma(m))},
\]

the exponent of \(p\) in \(D(m)\) is \(2,1,0\), according as \(p\) lies in
\(S_0,S_1,S_2\).  Therefore

\[
 \boxed{D(m)=Q_0^2Q_1},\qquad
 \boxed{\frac{m/\operatorname{rad}(m)}{D(m)^3}
       =\frac{Q_2}{Q_0^5Q_1^2}.} \tag{1}
\]

Thus the constant-one cubic bound for all exponent-two squares is exactly the
following finite-prime-set assertion.

**Squarefree cancellation-capacity conjecture.**  For every finite set \(S\)
of odd primes,

\[
 \boxed{Q_2\le Q_0^5Q_1^2.} \tag{2}
\]

This is independent of deficiency and is strictly targeted at shared-prime
cancellation.  If true, it proves the desired bound with constant one, rather
than \(10^{16}\), whenever every exponent of \(m\) is two.  It does not by
itself cover higher even exponents.

## 3. Complete cancellation of the largest prime

**Theorem.**  Let \(P\) be the largest prime divisor of the odd squarefree
integer \(r\).  If

\[
 P^2\mid\sigma(r^2),
\]

then there are exactly two primes \(p,s\mid r/P\) which supply \(P\), each to
the first power, and

\[
 \boxed{P=p+s+1.} \tag{3}
\]

**Proof.**  For every prime \(t\mid r/P\), we have \(t\le P-2\), so

\[
 t^2+t+1\le(P-2)^2+(P-2)+1<P^2.
\]

Consequently no single component is divisible by \(P^2\).  At least two
distinct components must be divisible by \(P\).  The roots of
\(X^2+X+1\) modulo the prime \(P\ne3\) number at most two, so there are exactly
two source primes, say \(p,s\), and both contributions have valuation one.
The sum of the two roots is \(-1\) modulo \(P\).  Hence

\[
 P\mid p+s+1.
\]

But \(0<p+s+1<2P\), so equality (3) follows.  This also proves uniqueness.

In network language: if the largest vertex belongs to \(S_2\), its complete
cancellation has a rigid two-parent additive certificate.  It cannot be
caused by one unusually high valuation or by three unrelated components.

## 4. Exact finite computation

The checker enumerates every odd squarefree root \(r\le10^7\), a total of
4,052,874 roots.  It verifies (1), tests (2), and checks theorem (3) whenever
the largest prime is completely cancelled.

Results:

- no failure of (2);
- 122 roots have their largest prime in \(S_2\), and every one has the exact
  two-parent certificate (3);
- the largest observed ratio in (1) is again attained at
  \(r=3\cdot13\cdot61=2379\):

\[
 S_2=\{3,13\},\qquad S_1=\{61\},\qquad S_0=\varnothing,
\]

and

\[
 \frac{Q_2}{Q_0^5Q_1^2}=\frac{39}{61^2}
 =\frac{2379}{61^3}\approx0.01048105348.
\]

Among roots whose *largest* prime is completely cancelled, the best ratio is
at

\[
 r=3\cdot13\cdot47\cdot61=111813,
\]

where \(61=13+47+1\), \(D(r^2)=47^2\), and the ratio is approximately
\(1.0373\times10^{-5}\).

These are finite exact results, not a proof of (2).

## 5. The record is an infinite one-prime local maximum

For \(S=\{3,13,61\}\), the component factorizations are

\[
 3^2+3+1=13,
\]
\[
 13^2+13+1=3\cdot61,
\]
\[
 61^2+61+1=3\cdot13\cdot97.
\]

Consider adjoining any new odd prime \(t\).  The only new prime already
supplied by the old set is \(97\), with incoming valuation one.  Adjoining
\(97\) multiplies the ratio (1) by \(97^{-2}\), since
\(97^2+97+1=3\cdot3169\).

Every other new \(t\) begins in \(S_0\).  The only existing denominator
prime it can completely cancel is \(61\); the primes 3 and 13 are already in
\(S_2\).  If \(61\nmid t^2+t+1\), the ratio is multiplied by \(t^{-5}\).  If
\(61\mid t^2+t+1\), it is multiplied by

\[
 \frac{61^3}{t^5}.
\]

The possible new odd primes below 17 are 5, 7 and 11, and direct reduction
shows that none supplies 61.  For \(t\ge17\), \(t^5>61^3\).  Hence adjoining
one prime always strictly lowers the ratio.  Direct exact evaluation shows
that deleting any one of 3, 13 or 61 also lowers it.

Thus the observed record is a strict local maximum under every one-prime
addition or deletion, with no size cutoff in the addition statement.  This
does not rule out an improving coordinated multi-prime move.

## 6. Open proof obligation

Theorem (3) suggests an induction on the largest fully cancelled prime:
replace that prime by its two smaller suppliers.  The obstruction is that the
suppliers may themselves lie in \(S_2\), and cancellation cycles can transfer
weight back into smaller vertices.  A proof of (2) needs a global charging
rule showing that every factor in \(Q_2\) can ultimately be paid for by the
five units of logarithmic capacity at an \(S_0\) vertex or the two units at an
\(S_1\) vertex.  The exact two-parent certificate is the first rigid input for
such a rule.

Run the accompanying checker with

```text
python3 -B verify_squarefree_network.py
```

All theorem checks and ratio comparisons use integer arithmetic.
