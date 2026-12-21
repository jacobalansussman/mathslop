# The cancelled-prime network has no closed two-core

Research note · 20 December 2026 · For independent review

## 1. Scope and status

Let \(S\) be a finite set of odd primes and put

\[
 B(t)=t^2+t+1.
\]

For the exponent-two square \(m=(\prod_{p\in S}p)^2\), let \(S_2\) denote
the primes \(p\in S\) for which

\[
 \sum_{t\in S}v_p(B(t))\ge2.
\]

These are precisely the primes completely cancelled from the reduced
denominator \(D(m)\).

This note proves that the weighted directed network induced by \(S_2\) has
no nonempty closed two-core.  Equivalently, it is one-degenerate with respect
to incoming valuation.  This is unconditional and does not require
deficiency.

The result does not by itself prove the core-boundary conjecture: cancellation
can still be reused across successive layers.  No novelty claim is made.

## 2. Empty two-core theorem

For a subset \(K\subseteq S_2\), define the incoming valuation internal to
\(K\) by

\[
 C_K(p)=\sum_{t\in K}v_p(B(t)),\qquad p\in K.
\]

**Theorem.**  Every nonempty subset \(K\subseteq S_2\) contains a prime
\(p\) satisfying

\[
 \boxed{C_K(p)\le1.} \tag{1}
\]

Consequently there is no nonempty \(K\subseteq S_2\) for which every vertex
receives at least two units from within \(K\).

**Proof.**  Suppose instead that \(C_K(p)\ge2\) for every \(p\in K\), and
let \(P\) be the largest prime in \(K\).  For every other \(t\in K\),
we have \(t\le P-2\), so

\[
 B(t)=t^2+t+1<P^2.
\]

Thus a single component cannot contribute two powers of \(P\).  At least two
distinct primes \(a,b\in K\) satisfy

\[
 P\mid B(a),\qquad P\mid B(b).
\]

The polynomial \(X^2+X+1\) has at most two roots modulo \(P\), so these are
the two roots.  Their sum is \(-1\) modulo \(P\).  Since
\(0<a+b+1<2P\), we obtain

\[
 P=a+b+1. \tag{2}
\]

Also \(P\ne3\), and the existence of a nontrivial cube root modulo \(P\)
gives \(P\equiv1\pmod3\).  Equation (2) then yields
\(a+b\equiv0\pmod3\).  Neither source can equal 3, since that would force
the other distinct prime to be divisible by 3.  Hence exactly one of
\(a,b\), say \(u\), satisfies

\[
 u\equiv2\pmod3.
\]

But no prime congruent to 2 modulo 3 can divide any value \(B(t)\): a divisor
other than 3 would make \(t\) a nontrivial cube root and therefore be
1 modulo 3.  Thus \(u\) receives zero cancellation from the entire set
\(S\), so \(u\notin S_2\).  This contradicts \(u\in K\subseteq S_2\).

## 3. Peeling formulation

Starting with \(K_0=S_2\), define recursively

\[
 K_{j+1}=\{p\in K_j:C_{K_j}(p)\ge2\}. \tag{3}
\]

The theorem implies that whenever \(K_j\ne\varnothing\), the inclusion
\(K_{j+1}\subsetneq K_j\) is strict.  Therefore

\[
 \boxed{K_j=\varnothing\text{ for some finite }j.} \tag{4}
\]

So there is no genuinely self-sustaining cancelled core.  Every completely
cancelled prime ultimately depends, through finitely many layers, on a prime
which still needs boundary support from \(S_0\cup S_1\).

This sharpens the interpretation of the product \(R\) in the preceding
core-product reduction.  The set

\[
 T=K_1
\]

is internally complete relative to the original \(S_2\), but it is not a
stable core: repeated peeling must destroy it.

## 4. What remains for the denominator bound

The theorem rules out a closed obstruction, but not a layered one.  A prime
removed early can supply several primes surviving to later layers, and its
component sum can be reused across those targets.  The remaining task is a
weighted charging inequality for this peeling order.

In particular, the core-boundary conjecture

\[
 \prod_{p\in K_1}p\le Q_0^3 \tag{5}
\]

would still imply the constant-2 denominator bound.  The empty two-core
theorem shows that any counterexample to (5) must be caused by amplification
across layers, not by an autonomous strongly supported component.

This is a useful qualitative restriction: there is always a boundary-facing
vertex available for an inductive argument.

## 5. Exact finite audit

The checker enumerates every odd squarefree root \(r\le10^7\) and applies the
peeling process (3).

Among all 4,052,874 roots, the peeling depths are:

- depth 0: 3,714,456 roots, with \(S_2=\varnothing\);
- depth 1: 337,851 roots;
- depth 2: 567 roots;
- no greater depth occurs.

Among the 4,023,515 deficient roots, the corresponding counts are
3,703,582; 319,550; and 383.

The checker also tests every nonempty subset of every enumerated \(S_2\), a
total of 393,250 subsets, and verifies (1) exactly.  The depth-two example

\[
 r=3\cdot7\cdot13\cdot263=71799
\]

peels first by removing \(\{7,13\}\), then by removing \(\{3\}\).

The depth-at-most-two observation is finite evidence only.  The strict
termination theorem has no cutoff.

Run

```text
python3 -B verify_empty_two_core.py
```

All valuation and subset checks use exact integer arithmetic.
