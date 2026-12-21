# Boundary charging in squarefree cancellation networks

Research note · 20 December 2026 · For independent review

## 1. Scope and status

Let \(S\) be a finite set of odd primes, let

\[
 r=\prod_{p\in S}p,\qquad m=r^2,
\]

and put \(B(t)=t^2+t+1\).  For each \(p\in S\), define

\[
 E_p=\sum_{t\in S}v_p(B(t)).
\]

As in the preceding squarefree-network note, write

\[
 S_0=\{p:E_p=0\},\quad S_1=\{p:E_p=1\},\quad
 S_2=\{p:E_p\ge2\},
\]

and \(Q_i=\prod_{p\in S_i}p\).  Then

\[
 \frac{m/\operatorname{rad}(m)}{D(m)^3}
 =\frac{Q_2}{Q_0^5Q_1^2}. \tag{1}
\]

This note proves the desired constant-one inequality whenever the completely
cancelled vertices do not supply one another.  It also proves that complete
cancellation of the largest prime necessarily has an uncancellable source.
Both statements are unconditional.  The case with directed edges inside
\(S_2\) remains open.  Nothing here proves the full denominator conjecture or
excludes odd perfect numbers, and no novelty claim is made.

## 2. Residue-class boundary

**Lemma.**  If an odd prime \(q\) divides \(B(t)\), then either \(q=3\) or

\[
 q\equiv1\pmod3. \tag{2}
\]

**Proof.**  If \(t\equiv1\pmod q\), then \(q\mid3\).  Otherwise \(t\) has
exact multiplicative order three modulo \(q\), so \(3\mid q-1\).

Consequently every prime \(q\equiv2\pmod3\) which belongs to \(S\) lies in
\(S_0\).  Such a prime can supply other vertices, but it can never receive
even one unit of cancellation itself.

## 3. The largest completely cancelled prime has an uncancellable parent

Recall the previously proved largest-prime theorem: if \(P\) is the largest
prime in \(S\) and \(P\in S_2\), then exactly two distinct primes \(p,s<P\)
supply \(P\), both to the first power, and

\[
 P=p+s+1. \tag{3}
\]

**Theorem.**  Under these hypotheses, exactly one of \(p,s\) is congruent to
2 modulo 3.  Calling it \(u\), we have

\[
 u\in S_0,\qquad P\mid B(u),\qquad
 \boxed{P\le B(u)<u^3<u^5.} \tag{4}
\]

**Proof.**  By (2), \(P\equiv1\pmod3\).  Equation (3) gives
\(p+s\equiv0\pmod3\).  Neither source can be 3: if one were 3, the other
would also be divisible by 3, contradicting distinctness.  Hence their
nonzero residues modulo 3 are 1 and 2 in some order.  The residue-2 source
\(u\) lies in \(S_0\) by the lemma.  Since it supplies \(P\), we have
\(P\mid B(u)\); and \(u\ge5\) gives the inequalities in (4).

Thus the top completely cancelled prime can always be charged to five units
of denominator capacity at a genuinely uncancellable source.  In fact it
uses fewer than three of those five logarithmic units.  What prevents an
immediate induction is that the component \(B(P)\) may itself promote several
smaller vertices into \(S_2\).

## 4. A proved case of the cancellation-capacity conjecture

Say that \(S_2\) is **internally independent** when

\[
 P\nmid B(t)\qquad\text{for every }P,t\in S_2. \tag{5}
\]

There are no self-edges automatically, so (5) excludes directed supply edges
between distinct completely cancelled vertices.

**Theorem.**  If \(S_2\) is internally independent, then

\[
 \boxed{Q_2<Q_0^5Q_1^2}. \tag{6}
\]

Consequently

\[
 \boxed{m<\operatorname{rad}(m)D(m)^3}. \tag{7}
\]

**Proof.**  Under (5), every unit received by a prime \(P\in S_2\) comes
from a source in \(S_0\cup S_1\).  Therefore

\[
 Q_2^2
 \le \prod_{P\in S_2}P^{E_P}
 =\prod_{t\in S_0\cup S_1}
   \prod_{P\in S_2}P^{v_P(B(t))}
 \le\prod_{t\in S_0\cup S_1}B(t). \tag{8}
\]

For every odd prime \(t\), the deliberately loose bounds

\[
 B(t)<t^{10},\qquad B(t)<t^4
\]

hold.  Apply the first to \(S_0\) and the second to \(S_1\) in (8):

\[
 Q_2^2<Q_0^{10}Q_1^4.
\]

Taking square roots proves (6), and (7) follows from (1).

This includes, in particular, every network with at most one completely
cancelled prime.  A counterexample to the squarefree cancellation-capacity
conjecture must contain a directed edge from one member of \(S_2\) to another.
Combined with the mutual-cycle classification, an isolated two-cycle is not
enough: it supplies only one unit in each direction and still needs boundary
support.

## 5. Exact finite audit

The checker enumerates all 4,052,874 odd squarefree roots \(r\le10^7\).
It recomputes \(S_0,S_1,S_2\) exactly and verifies (1), (4), and (6).

The population divides as follows:

- 4,026,775 roots have internally independent \(S_2\);
- 26,099 roots contain at least one directed edge inside \(S_2\);
- the counts by \(|S_2|=0,1,2,3,4\) are respectively
  3,714,456; 312,114; 25,750; 553; and 1.

The best ratio in the proved internally independent class is the trivial
root \(r=3\), with \(1/243\).  The global record \(r=2379\) lies in the
remaining internally connected class because 3 and 13 form a mutual
unit-valuation cycle.

The unique enumerated root with four completely cancelled primes is

\[
 r=3\cdot7\cdot11\cdot13\cdot19\cdot107=6105099,
\]

with \(S_2=\{3,7,13,19\}\), \(D(r^2)=1385329\), and ratio approximately
\(2.30\times10^{-12}\).  It is not remotely close to a counterexample.

These counts are finite evidence only.  The two theorems above do not depend
on the cutoff.

## 6. Remaining proof obligation

The squarefree problem is now reduced to networks in which completely
cancelled primes directly supply other completely cancelled primes.  The
next useful target is a charging theorem for the directed subgraph induced
by \(S_2\).  The boundary lemma supplies five units at every
\(2\bmod3\) source, while mutual two-cycles consume only one unit in each
direction.  The unresolved configuration is a longer or externally
reinforced \(S_2\) component whose outgoing promotions reuse boundary
capacity.

Run

```text
python3 -B verify_boundary_charging.py
```

All comparisons are exact integer comparisons.
