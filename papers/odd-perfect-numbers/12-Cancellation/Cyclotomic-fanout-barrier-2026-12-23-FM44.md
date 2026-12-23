# A cyclotomic fan-out barrier and the missing feedback coordinate

**Date:** 2026-12-23  
**Run:** FM44  
**Status:** unconditional elementary valuation formulas, classical existence constructions, and an exact OPN routing corollary. General odd-perfect-number nonexistence and finiteness remain open.

## 1. Purpose

FM43 proved that every nonempty set of exact-square primes in a hypothetical odd perfect number has an exponentially large outside boundary denominator. The proposed next step was a reverse capacity bound: perhaps one Euler or higher-exponent divisor sum could pay only uniformly many of those ports.

This note gives an exact counterexample to that local strategy. A single divisor sum can supply two valuation units to arbitrarily many prescribed primes. This is already possible for an exact-square source. Thus no bound uniform in both the number and sizes of target primes can follow from one divisor-sum row alone.

The same calculation identifies the information a global theorem must retain: exponent-label height, source height, and the targets' outgoing feedback equations.

## 2. Exact valuation decomposition

Let (r,q) be distinct odd primes, let (ege1), and put (n=e+1). If (d=operatorname{ord}_q(r)), then

\[
\sigma(r^e)=\frac{r^n-1}{r-1}.
\]

### Proposition 1 (label-or-Wieferich decomposition)

If (q\mid\sigma(r^e)), then either:

1. (d=1), in which case (q\mid n) and
   \[
   v_q(\sigma(r^e))=v_q(n);
   \tag{1}
   \]
2. or (d>1), (d\mid n), and
   \[
   v_q(\sigma(r^e))
   =v_q(r^d-1)+v_q(n/d).
   \tag{2}
   \]

This is the lifting-the-exponent lemma applied to (r^n-1); in the second case (q\nmid r-1). Since (d\mid q-1), one also has (q\nmid d).

Consequently, if (v_q(\sigma(r^e))\ge2), then the second unit is paid in one of only two ways:

- **label payment:** (q^2\mid n) when (d=1), or (q\mid n) when (d>1);
- **base payment:** (d>1) and (q^2\mid r^d-1), a cyclotomic Wieferich condition.

Separate summaries of the base and exponent therefore lose the decisive alternative. The pair

\[
\bigl(v_q(n),\ v_q(r^d-1)-1\bigr)
\tag{3}
\]

is the smallest exact two-coordinate record of the extra valuation beyond the ordinary primitive factor.

## 3. Unbounded fan-out from the exponent label

Let (S) be any finite set of odd primes and put

\[
n=\prod_{q\in S}q^2,
\qquad e=n-1.
\]

Choose a prime (r\equiv1\pmod{\prod_{q\in S}q}), which exists by Dirichlet's theorem. Equation (1) gives

\[
\boxed{v_q(\sigma(r^e))=2\quad(q\in S).}
\tag{4}
\]

Thus one regular prime-power component can pay arbitrarily many exact double ports merely by storing their squares in its exponent label (e+1). The fan-out is not free: (prod q^2\mid e+1). Any valid capacity theorem must charge label height.

## 4. Unbounded fan-out at exponent two

The label is not the only escape.

### Theorem 2 (exact-square CRT fan-out)

For every finite set (S) of primes (q\equiv1\pmod3), there are infinitely many primes (r) such that

\[
\boxed{v_q(r^2+r+1)=2\quad(q\in S).}
\tag{5}
\]

**Proof.** For each (q\in S), the polynomial (X^2+X+1) has two nontrivial cube roots modulo (q). Its derivative is nonzero there, so each root lifts uniquely modulo (q^k). Choose a class modulo (q^3) which is a root modulo (q^2) but not modulo (q^3). The Chinese remainder theorem combines these choices into one reduced class modulo (prod q^3). Dirichlet's theorem gives infinitely many primes in that class. Each has valuation exactly two at every (q\in S). (square)

This disproves any size-free local out-degree bound even when the supplier itself has exponent two. The exact height charge is

\[
\prod_{q\in S}q^2\mid r^2+r+1,
\qquad
\boxed{\prod_{q\in S}q<r+1.}
\tag{6}
\]

So arbitrary fan-out is possible only by making the source at least as large as the product of its targets. A theorem may charge source height, but it cannot ignore it.

## 5. Exact routing inside a hypothetical OPN

Let (T) be the set of primes (p) with (p^2\parallel N), and write

\[
T_1=\{p\in T:p\equiv1\pmod3\},
\qquad
T_2=\{p\in T:p\equiv2\pmod3\}.
\]

Let (H=N/\prod_{p\in T}p^2) be the Euler/higher-exponent part.

Every prime divisor of (r^2+r+1) is (3) or is (1\pmod3). Therefore no exact-square row supplies any prime in (T_2). Exact perfection gives

\[
\boxed{\prod_{q\in T_2}q^2\mid\sigma(H)<2H.}
\tag{7}
\]

On the other hand, every (p\in T_1) supplies exactly one factor of (3), while (p=3) and every (p\in T_2) supply none. Hence

\[
\boxed{v_3(N)=|T_1|+v_3(\sigma(H)).}
\tag{8}
\]

In particular

\[
|T_1|\le v_3(N),
\qquad
25^{|T_2|}<2H,
\tag{9}
\]

and

\[
|T|\le \mathbf1_{3^2\parallel N}+v_3(N)+\frac{\log(2H)}{\log25}.
\tag{10}
\]

Equations (7)--(8) are a two-ledger refinement of FM43. The (2\pmod3) sector must spend outside prime-power height; the (1\pmod3) sector must spend exponent capacity at the single prime (3). This is uniform and uses exact integer valuations.

## 6. Consequence for the global research program

FM43's remaining gap cannot be closed by proving that one divisor sum has bounded fan-out. Theorem 2 is an exact counterexample. Nor is charging the exponent label alone sufficient: Theorem 2 keeps (e=2) and pays through source height.

The viable global target is therefore a **feedback-charged capacity theorem**:

> When a source block spends large label/source height to fill many exact-square ports, the divisor sums of those targets must return comparable new valuation height outside the block; the returned height cannot be recycled indefinitely through the same finite set of primes.

This is independently meaningful as a rigidity statement for finite systems of cyclotomic divisibility equations. It is stronger than a local squarefree-value conjecture and weaker than OPN nonexistence.

The recent `residue-ranks` MathSlop paper supplies the appropriate warning from the representation side: pairwise compatibility can preserve every separate test while missing a joint integral obstruction. Here the analogue is literal. Base height and label height each permit arbitrary fan-out; only the joint feedback system can potentially contradict perfection.

The next concrete attack should contract each exact double-port hyperedge, attach the two-coordinate cost (3), and apply FM43 recursively to the returned target rows. A successful inequality must telescope source height and label height while leaving a strictly positive amount of unrecycled feedback at every contraction.

## 7. Verification and boundaries

`verify_FM44_20261223.py`:

- constructs exact-double CRT examples for one through five simultaneous targets;
- checks the label-encoded construction;
- verifies Proposition 1 on a finite grid of primes and even exponents.

### Reproduction

```bash
python3 -m pip install 'sympy==1.14.0'
python3 verify_FM44_20261223.py
```

The computation is not formal verification. The infinite constructions use the classical Hensel, Chinese-remainder, Dirichlet and lifting-the-exponent theorems. No novelty claim is made.
