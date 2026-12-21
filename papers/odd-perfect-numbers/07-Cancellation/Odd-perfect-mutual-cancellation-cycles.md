# Mutual cancellation cycles in exponent-two divisor sums

Research note · 20 December 2026 · For independent review

## 1. Scope and status

Write

\[
 B(x)=x^2+x+1=\sigma(x^2).
\]

This note classifies every coprime pair of positive integers satisfying the
mutual divisibilities

\[
 a\mid B(b),\qquad b\mid B(a). \tag{1}
\]

For distinct prime bases, (1) is exactly a directed two-cycle in the
exponent-two cancellation network.  The classification is unconditional and
shows that both directed valuations are exactly one.  Thus a mutual prime
two-cycle cannot completely cancel either square without support from at
least one additional component.

The result does not prove the global cancellation-capacity conjecture.  No
claim of novelty is made; the descent has the form of a classical
Vieta-jumping argument.

## 2. Descent and complete classification

**Theorem.**  Define the integer sequence

\[
 x_0=1,\qquad x_1=3,\qquad
 x_{n+2}=5x_{n+1}-x_n-1. \tag{2}
\]

If \(1\le a<b\) are coprime positive integers, then

\[
 a\mid B(b),\qquad b\mid B(a)
\]

if and only if \((a,b)=(x_n,x_{n+1})\) for some \(n\ge0\).

**Proof.**  Suppose first that \((a,b)\) satisfies (1), and put

\[
 c=\frac{B(a)}b.
\]

Since \(b>a\),

\[
 0<c<\frac{a^2+a+1}{a}=a+1+\frac1a.
\]

Thus \(c\le a+1\).  The alternatives \(c=a\) and \(c=a+1\) are both
impossible, because

\[
 \gcd(B(a),a)=\gcd(B(a),a+1)=1.
\]

Hence \(c<a\).
Moreover, \(bc=B(a)\equiv1\pmod a\).  Multiplying
\(b^2+b+1\equiv0\pmod a\) by \(c^2\) gives

\[
 c^2+c+1\equiv0\pmod a.
\]

Thus \((c,a)\) again satisfies the two mutual divisibilities.  Also
\(\gcd(c,a)=1\), since every common divisor would divide both \(a\) and
\(B(a)\).

This strictly decreasing descent eventually reaches a pair \((1,d)\).
Then \(d\mid B(1)=3\), and the nontrivial terminal pair is \((1,3)\).
Reversing the descent gives

\[
 x_{n-1}x_{n+1}=B(x_n). \tag{3}

The conic invariant

\[
 x_n^2+x_{n+1}^2-5x_nx_{n+1}+x_n+x_{n+1}+1=0 \tag{4}

holds at \((1,3)\).  Replacing one root of (4), viewed as a quadratic,
by the other gives exactly the linear recurrence (2), so (4) and (3) are
preserved.  Consequently every adjacent pair in (2) satisfies (1), and the
descent proves that there are no others.

The sequence begins

\[
 1,3,13,61,291,1393,6673,31971,153181,\ldots
\]

and (3) explains every mutual divisibility directly.

## 3. Prime two-cycles have unit valuations

**Corollary.**  If \(p<q\) are odd primes and

\[
 q\mid p^2+p+1,qquad p\mid q^2+q+1, \tag{5}
\]

then \((p,q)=(x_n,x_{n+1})\) for some \(n\), and

\[
 \boxed{v_q(p^2+p+1)=v_p(q^2+q+1)=1.} \tag{6}
\]

**Proof.**  The classification applies.  From (3),

\[
 B(p)=x_{n-1}q.
\]

Since \(x_{n-1}<p<q\), the first valuation in (6) is one.  Similarly,

\[
 B(q)=p x_{n+2}.
\]

If \(p\mid x_{n+2}\), recurrence (2) gives \(5q\equiv1\pmod p\).
But \(q^2+q+1\equiv0\pmod p\); multiplying this congruence by 25 then
gives

\[
 1+5+25=31\equiv0\pmod p.
\]

Therefore \(p=31\).  The recurrence modulo 31 has period 16, with one
period

\[
 1,3,13,30,12,29,8,10,10,8,29,12,30,13,3,1,
\]

and contains no zero.  Thus 31 is not a sequence term, a contradiction.
Hence \(p\nmid x_{n+2}\), proving the second valuation in (6).

## 4. Consequence for the cancellation network

For a squarefree root \(r\), let an arrow \(u\to v\) carry weight
\(v_v(B(u))\).  A prime \(v\) disappears from
\(D(r^2)=r^2/\gcd(r^2,\sigma(r^2))\) only after it receives total incoming
weight at least two.

The corollary says that a two-vertex directed cycle contributes the pattern

\[
 p\mathrel{\mathop{\rightleftarrows}^{1}_{1}}q.
\]

It leaves both vertices with denominator exponent one.  Complete
cancellation of either member requires a third source or a non-cyclic
high-valuation edge.  The two-cycle therefore cannot be treated as a
self-sustaining cancellation block in a proof of

\[
 Q_2\le Q_0^5Q_1^2.
\]

This removes the smallest plausible obstruction to a global charging
argument.  Longer cycles and a two-cycle with external support remain open.

## 5. Reproducible checks

The accompanying checker performs four exact tasks:

1. verifies identities (3) and (4) along the first 60 sequence terms;
2. verifies the complete period modulo 31;
3. exhaustively finds the mutual prime pairs with smaller prime below
   200,000 and compares them with consecutive sequence terms; and
4. tests every two-prime addition from the 2,261 odd primes below 20,000 to
   the record network \(\{3,13,61\}\).  None improves its ratio
   \(39/61^2\).

The last item is finite evidence only; the Vieta classification and unit
valuation corollary are proved without a cutoff.

Run

```text
python3 -B verify_mutual_cycles.py
```

The checker uses only the Python standard library and exact integer
arithmetic.
