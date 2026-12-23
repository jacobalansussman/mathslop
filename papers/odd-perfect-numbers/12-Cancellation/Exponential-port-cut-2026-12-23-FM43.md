# An exponential cut bound for the exact-square cancellation subsystem

**Date:** 2026-12-23  
**Run:** FM43  
**Status:** unconditional elementary denominator inequalities and an OPN cut corollary; finite experiments are supplementary. General odd-perfect-number nonexistence remains open.

## 1. Purpose

FM42 contracted every reciprocal \(\Phi_3\)-component of exact-square primes to at most three vertices. The remaining problem was whether arbitrarily many contracted components could wire their exposed ports together through one-way edges.

This note proves that any set of exact-square vertices has an exponentially large joint boundary denominator. The estimate is uniform in the number and sizes of its primes and does not contain a product of internally shared large primes.

For a finite nonempty set \(C\) of odd primes, put

\[
m_C=\prod_{p\in C}p^2,
\qquad
D_C=\frac{m_C}{\gcd(m_C,\sigma(m_C))},
\qquad
U_C=\frac{\sigma(m_C)}{\gcd(m_C,\sigma(m_C))}.
\]

Let

\[
a=|\{p\in C:p\equiv1\pmod3\}|,
\qquad
b=|\{p\in C:p\equiv2\pmod3\}|,
\]

and let \(c=1\) when \(3\in C\), otherwise \(c=0\). Thus \(|C|=a+b+c\).

## 2. Two exact summaries

### Lemma 1 (zero cancellation in the \(2\bmod3\) sector)

If \(p\equiv2\pmod3\) is prime, then

\[
p\nmid q^2+q+1
\]

for every odd prime \(q\).

Indeed, if \(p\mid\Phi_3(q)\), either \(q\equiv1\pmod p\), forcing \(p=3\), or \(q\) has order three modulo \(p\), forcing \(p\equiv1\pmod3\). Both contradict \(p\equiv2\pmod3\).

Consequently

\[
\prod_{\substack{p\in C\\p\equiv2\ (3)}}p^2\mid D_C,
\qquad
\boxed{25^b\le D_C.}
\tag{1}
\]

### Lemma 2 (the \(3\)-adic surplus)

For an odd prime \(p\),

\[
v_3(p^2+p+1)=
\begin{cases}
1,&p\equiv1\pmod3,\\
0,&p\equiv2\pmod3\text{ or }p=3.
\end{cases}
\]

Hence \(v_3(\sigma(m_C))=a\), while \(v_3(m_C)=2c\). Combining this exact valuation with

\[
\frac{p^2}{p^2+p+1}\ge
\begin{cases}
49/57,&p\equiv1\pmod3,\\
25/31,&p\equiv2\pmod3,\\
9/13,&p=3,
\end{cases}
\]

gives

\[
\boxed{
49^a25^b\le13\,19^a31^bD_C.}
\tag{2}
\]

If \(3\notin C\), the factor \(13\) disappears:

\[
\boxed{
49^a25^b\le19^a31^bD_C.}
\tag{3}
\]

For completeness, the only delicate combined factor is

\[
U_C\left(\frac9{13}\right)^c\ge\frac{3^a}{13};
\]

when \(c=1\), check \(a=0,1\) directly and use \(3^{a-2}(9/13)=3^a/13\) for \(a\ge2\).

These inequalities were independently reconstructed after reviewing Gemini's `_ac3` handoff. The present proof does not rely on its uncompiled Lean draft.

## 3. The 11:4 common lift

The summaries (1) and (2) are separately lopsided: (1) sees only \(b\), while (2) loses a factor \(25/31\) for each such prime. Their first integer weighting that grows by a factor greater than two in both directions is eleven copies of (2) and four copies of (1).

The exact integer comparisons are

\[
49^{11}>2^{15}19^{11},
\qquad
25^{15}>2^{15}31^{11},
\qquad
13^{11}<2^{41}.
\]

Raising (2) to the eleventh power, (1) to the fourth, and multiplying yields

\[
D_C^{15}>
\frac{2^{15(a+b)}}{2^{41}}.
\tag{4}
\]

When \(3\notin C\), use (3) and omit the last denominator entirely:

\[
\boxed{D_C>2^{|C|}.}
\tag{5}
\]

When \(3\in C\), \(|C|=a+b+1\), and (4) gives the convenient integral-power form

\[
\boxed{D_C>2^{|C|-4}.}
\tag{6}
\]

No logarithms or real-number estimates are needed: if either displayed conclusion failed, raising it to the fifteenth power would contradict the exact integer inequalities above.

The weighting \(11:4\) is minimal among positive integer combinations producing base two simultaneously in both residue directions.

## 4. Exact OPN cut theorem

Let \(N\) be a hypothetical odd perfect number, and let \(C\) be any nonempty subset of primes satisfying \(p^2\parallel N\). Write

\[
E_C=\prod_{r^e\parallel N,\ r\notin C}\sigma(r^e).
\]

For each \(q\in C\), exact perfection gives

\[
2=v_q(N)=v_q(\sigma(m_C))+v_q(E_C).
\]

Therefore the missing internal valuation vector is exactly the denominator vector:

\[
\boxed{D_C\mid E_C.}
\tag{7}
\]

Combining (5)--(7):

### Theorem 3 (uniform exponential port cut)

For every nonempty exact-square subset \(C\) of a hypothetical OPN,

\[
3\notin C\quad\Longrightarrow\quad
E_C\ge D_C>2^{|C|},
\]

and

\[
3\in C\quad\Longrightarrow\quad
E_C\ge D_C>2^{|C|-4}.
\]

In particular no nonempty collection of exact-square vertices can close all its incoming valuation ports internally. More quantitatively, the outside divisor sums must carry exponential height in the number of vertices behind the cut.

For the full exact-square set \(T\), the outside consists only of the Euler component and regular components of exponent at least four. Thus, if

\[
H=Q^{v_Q(N)}\prod_{\substack{e^a\parallel N\\e\ne Q,\ a\ge4}}e^a,
\]

then

\[
3\notin T\Longrightarrow \sigma(H)>2^{|T|},
\qquad
3\in T\Longrightarrow \sigma(H)>2^{|T|-4}.
\]

This is a genuine separation theorem: an arbitrarily large exponent-two subsystem requires exponentially large support from the higher-exponent/Euler subsystem.

## 5. Relation to FM42 and denominator pressure

FM42 showed each reciprocal component has at most three vertices. Theorem 3 applies simultaneously to any union of those components, including every one-way chord between them. Thus reciprocal contraction does not hide a large internally closed directed block.

For the exceptional component \(C=\{3,13,61\}\), direct calculation gives \(D_C=61\). The single exposed denominator prime is exactly FM42's missing incoming valuation port at \(61\).

The argument still does **not** bound the absolute sizes of the outside primes. A small number of enormous higher-exponent components could in principle pay the exponential cut. The remaining gap is now explicit: prove a uniform upper bound on how much port height one Euler or higher-exponent divisor sum can supply, or derive a contradictory reverse inequality from its own exponent class.

## 6. ATG / representation transfer

This is a concrete common-lift calculation. The \(3\)-adic summary and the zero-cancellation summary are each incomplete. Retaining both and taking the minimal product combination \(11:4\) produces a scalar invariant that grows in every residue direction.

Recursing on the obstruction therefore succeeds: after FM42 contracts reciprocal blocks, FM43 applies the same joint-summary method to arbitrary unions of the contracted blocks. Intermediate representation cost is constant—two residue counts and one denominator—and the final inequality is uniform under recursion.

No complexity-class assumption, change of field, or inference from proof compression is used.

## 7. Verification and boundaries

`verify_FM43_20261223.py` checks the three large integer comparisons, proves by exhaustive rational search that \(11:4\) is the first feasible integer weighting, and tests every nonempty subset of the first twelve odd primes. It also verifies \(D(3^2\cdot13^2\cdot61^2)=61\).

### Reproduction

```bash
python3 -m pip install 'sympy==1.14.0'
python3 verify_FM43_20261223.py
```

The computation is not formal verification. General OPN nonexistence remains open, and no novelty claim is made.
