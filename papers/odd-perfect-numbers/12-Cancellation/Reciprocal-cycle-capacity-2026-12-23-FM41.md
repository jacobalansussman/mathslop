# Uniform capacity of reciprocal cyclotomic cancellation cycles

**Date:** 2026-12-23  
**Run:** FM41  
**Status:** unconditional label-three theorem and OPN graph corollary; finite experiments and an explicitly conjectural higher-label extension. General odd-perfect-number nonexistence remains open.

## 1. Why this advances the global cancellation problem

Let \(p^2\parallel N\) and \(q^2\parallel N\) be exact-square components of a hypothetical odd perfect number. Since

\[
\sigma(p^2)=p^2+p+1=\Phi_3(p),
\]

a reciprocal cancellation pair would satisfy

\[
q\mid\Phi_3(p),\qquad p\mid\Phi_3(q).
\]

The central question is whether either cross-edge can consume both valuation units required at its target. It cannot.

## 2. Reciprocal label-three valuation theorem

### Theorem 1

For distinct odd primes \(p,q\), if

\[
q\mid p^2+p+1,qquad p\mid q^2+q+1,
\]

then

\[
\boxed{
v_q(p^2+p+1)=v_p(q^2+q+1)=1.}
\]

This bound is uniform in both prime sizes.

### Proof

Assume \(p<q\). The forward valuation is immediate from size:

\[
0<p^2+p+1<(p+1)^2\le q^2.
\]

Thus \(q^2\nmid p^2+p+1\).

For the reverse valuation, suppose for contradiction that

\[
p^2\mid q^2+q+1.
\]

Write

\[
p^2+p+1=kq.
\]

Both sides are odd, so \(k\) is odd. Since \(q>p\), one has \(k\le p+1\). The cases \(k=p\) and \(k=p+1\) are impossible after reducing \(p^2+p+1\) modulo \(p\) and \(p+1\), respectively. Hence

\[
1\le k\le p-1.
\]

Multiplying \(q^2+q+1\equiv0\pmod{p^2}\) by \(k^2\), and using

\[
kq=p^2+p+1\equiv p+1\pmod{p^2},
\]

gives

\[
p^2\mid E:=(p+1)^2+k(p+1)+k^2.
\]

Now \(E>p^2\). If \(k\le p-2\), monotonicity in \(k\) gives

\[
E\le 3p^2-3p+3<3p^2.
\]

If \(k=p-1\), then \(E=3p^2+1\), which is not divisible by \(p^2\). Therefore the only possible multiple in the first case would be \(E=2p^2\). But \(E\) and \(p^2\) are odd, so their quotient is odd, not 2. Contradiction.

Thus \(p^2\nmid q^2+q+1\), proving both exact valuations. ∎

The proof is elementary and does not change fields or relax the integer valuations.

## 3. Exact OPN residual-capacity corollary

For every prime \(t\mid N\), perfection gives the exact balance

\[
v_t(N)=\sum_{r^a\parallel N}v_t(\sigma(r^a)).
\]

Also \(t\nmid\sigma(t^a)\), so there is no self-supply.

### Corollary 2

Suppose \(p^2\parallel N\), \(q^2\parallel N\), and the two exact-square components form a reciprocal pair. Then

\[
\sum_{r^a\parallel N,\ r\ne p,q}v_p(\sigma(r^a))=1,
\]

and

\[
\sum_{r^a\parallel N,\ r\ne p,q}v_q(\sigma(r^a))=1.
\]

Thus each reciprocal edge spends exactly one of the target's two available valuation units, and each endpoint retains exactly one unit for all external suppliers combined. No uncontrolled shared prime product remains on a reciprocal edge.

## 4. Reciprocal cancellation graph

Let \(G_3(N)\) have as vertices the primes \(p\) with \(p^2\parallel N\). Join \(p\) and \(q\) when both

\[
q\mid\sigma(p^2),\qquad p\mid\sigma(q^2).
\]

### Corollary 3 (path-cycle rigidity)

Every vertex of \(G_3(N)\) has degree at most two. More precisely, if its reciprocal degree is \(d\), then exactly \(2-d\) incoming valuation units must come from outside its reciprocal neighbors.

Consequently every connected component of \(G_3(N)\) is a path, an isolated vertex, or a cycle. Branching reciprocal cancellation is impossible.

This is a weak but genuinely uniform cancellation bound: it is independent of the number and sizes of all primes participating in \(N\). It does not yet rule out cycles of length at least three. Those cycles are now the exact rigidity obstruction to attack.

For a disjoint reciprocal pair, two external valuation units are required in total. For a reciprocal path, the endpoints retain one external unit each. A reciprocal cycle spends both units at every vertex internally and is therefore the only closed reciprocal geometry.

## 5. Higher-label conjecture

For an odd prime label \(\ell\), exact exponent \(\ell-1\) gives

\[
\sigma(p^{\ell-1})=\Phi_\ell(p).
\]

The natural extension is:

> **Reciprocal cyclotomic square-freeness conjecture.** Let \(\ell\) be an odd prime and let \(p\ne q\) be odd primes. If
> \[
> q\mid\Phi_\ell(p),\qquad p\mid\Phi_\ell(q),
> \]
> then
> \[
> v_q(\Phi_\ell(p))=v_p(\Phi_\ell(q))=1.
> \]

Theorem 1 proves the conjecture for \(\ell=3\). For larger \(\ell\), the reverse square divisibility is a cyclotomic Wieferich-type condition, and no proof is claimed.

If the conjecture holds, a reciprocal edge between two exact \((\ell-1)\)-exponent components spends only one unit at each end. Each endpoint therefore retains \(\ell-2\) units of external demand. This would give a uniform capacity theorem simultaneously across all prime labels.

## 6. Finite experiment

The accompanying standard-library checker searched

\[
\ell\in\{3,5,7,11,13,17,19\},\qquad p,q<100000.
\]

It found 16 reciprocal pairs and no square-back edge:

| \(\ell\) | Reciprocal pairs |
|---:|---|
| 3 | \((3,13),(13,61)\) |
| 5 | \((5,11),(5,71),(11,3221),(61,131),(101,491)\) |
| 7 | \((7,29),(7,4733)\) |
| 11 | \((11,15797),(67,89)\) |
| 13 | \((13,53),(599,45137)\) |
| 17 | \((17,10949),(443,953)\) |
| 19 | \((7867,19381)\) |

This is evidence only. It neither proves the higher-label conjecture nor rules out a larger counterexample.

## 7. Relation to ATG and the remaining global gap

Separate divisibility summaries record two locally possible edges. The joint integer valuation tensor records that each target has capacity two. Theorem 1 says the reciprocal exchange operator is square-zero with respect to excess capacity: it cannot transfer a second unit in either direction.

Reapplying the method to the obstruction identifies the remaining geometries precisely:

1. paths must obtain their endpoint capacity from outside;
2. only cycles can close internally;
3. a global incompatibility theorem now needs either to rule out reciprocal cycles of length at least three or to show that their nonreciprocal outgoing factors exceed the remaining global budget.

The argument still does **not** control arbitrary one-way edges, higher exponents, or the product of all primes on a long cycle. Those are open gaps.

## 8. Independent input and verification boundary

Gemini Milestones 990, 995, and 1000 were reviewed independently. Milestone 1000 contains a draft pure-kernel version of the no-square-back lemma. The proof above was reconstructed and checked independently; the OPN residual-capacity and path-cycle corollaries are the present transfer to the global cancellation problem. Gemini's modules after number 29 remain described as statically audited, not remotely compiled. Its other recent OPN reductions retain the stated size/slack restrictions.

`verify_FM41_20261223.py` performs the finite experiment and exact valuation checks. It is not formal verification. No novelty claim is made.

## Reproduction

```bash
python3 verify_FM41_20261223.py
```

Expected final lines:

```text
reciprocal pairs found: 16; square-back pairs found: 0
finite experiment only; label-three all-size theorem proved separately
```
