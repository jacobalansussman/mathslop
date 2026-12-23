# Cofactor contraction and the central-prime height barrier

**Date:** 2026-12-23  
**Run:** FM40  
**Status:** unconditional Pell identities and gcd statements; a conditional primitive-triple theorem under simultaneous primality; finite exact checks. General odd-perfect-number nonexistence remains open.

## 1. Result in one paragraph

FM39's rank-one Pell tensor can be contracted so that its entire square-root-sized common span disappears. If

\[
A_j+B_j\sqrt3=(2+\sqrt3)^j,
\quad m=2n+1,
\]

and

\[
a=A_n,\ b=B_n,\ U=A_{n+1},\ V=B_{n+1},
\quad x=\frac{3B_m-1}{2},\ z=\frac{A_m}{2},
\]

then

\[
\boxed{Uz-Vx=a+b.}
\]

The three coefficients \(U,V,a+b\) are pairwise coprime. If the central values \(x,z\) are both prime, this becomes a primitive positive equation

\[
Vx+(a+b)=Uz.
\]

This completely removes the uncontrolled product of primes in the common factor \(3B_n\). Nevertheless ordinary \(abc\) is vacuous on the resulting triple: its radical already contains the two distinct primes \(x,z\), and

\[
xz>Uz.
\]

Thus even after exact cofactor cancellation, the central primes themselves make the radical larger than the height. A useful height argument must discount or couple the two central prime coordinates; standard one-equation \(abc\) cannot do it.

## 2. Correction and strengthening of FM39

FM39 stated its four exact edge-gcd formulas under the canonical condition \(6\mid n\). That restriction is unnecessary.

### Theorem 1 (all-index four-edge gcd tensor)

For every \(n\ge1\), the exact tensor factorization

\[
\begin{pmatrix}
x-1&z-1\\
z+1&(x+2)/3
\end{pmatrix}
=
\begin{pmatrix}3b\\a\end{pmatrix}
\begin{pmatrix}U&V\end{pmatrix}
\]

has edge gcds

\[
\begin{aligned}
\gcd(x-1,z-1)&=3b,\\
\gcd(x-1,z+1)&=U,\\
\gcd\!\left(z-1,(x+2)/3\right)&=V,\\
\gcd\!\left(z+1,(x+2)/3\right)&=a.
\end{aligned}
\]

### Proof

The Pell norm gives \(\gcd(A_k,B_k)=1\). It also gives the stronger statement

\[
\gcd(A_k,3B_k)=1
\]

for every \(k\): a common prime different from 3 would divide both Pell coordinates, while 3 cannot divide \(A_k\) because
\(A_k^2-3B_k^2=1\). Apply these coprimalities to the rows and columns of the outer product. ∎

This is a genuine strengthening of FM39, not a change to its rank-one obstruction.

## 3. Exact cofactor contraction

### Theorem 2 (exchange contraction)

For every \(n\ge1\),

\[
\boxed{Uz-Vx=U-V=a+b.}
\]

Moreover,

\[
\gcd(U,V)=\gcd(U,a+b)=\gcd(V,a+b)=1.
\]

### Proof

From FM39,

\[
x=1+3bU,\qquad z=1+3bV.
\]

Therefore

\[
Uz-Vx=U(1+3bV)-V(1+3bU)=U-V=a+b.
\]

The coefficient gcds follow from

\[
U-2(a+b)=b,\qquad 2(a+b)-V=a,
\]

and \(\gcd(a,b)=\gcd(U,V)=1\). ∎

In ATG language, the alternating contraction by the cofactor row \((U,V)\) annihilates the common-span coordinate \(3b\) exactly. This is the joint test that separate linear summaries miss.

## 4. Conditional primitive triple

### Theorem 3

If \(x\) and \(z\) are both prime, then

\[
Vx+(a+b)=Uz
\]

is pairwise primitive.

### Proof

For \(n\ge1\),

\[
x>z>a+b,qquad x>U,qquad z>V.
\]

The primes \(x,z\) are distinct. Hence neither can divide any of the smaller opposite coefficients. Combine this with Theorem 2's pairwise coefficient coprimality to obtain

\[
\gcd(Vx,a+b)=\gcd(a+b,Uz)=\gcd(Vx,Uz)=1.
\]

∎

## 5. Uniform residual bound

The contraction gives the exact rational approximation

\[
0<\frac UV-\frac xz
=\frac{a+b}{Vz}.
\]

Since \(a+b<V\), this is already less than \(1/z\). A denominator-only form follows from \(a\le2b\) for \(n\ge1\), whence \(V=a+2b\le4b\) and

\[
z=1+3bV\ge 1+\frac34V^2.
\]

Consequently

\[
\boxed{
0<\frac UV-\frac xz<\frac{4}{3V^2}.}
\]

This is a weak uniform cancellation estimate independent of the number and sizes of prime factors. It does not contradict anything: \(U/V\) is already a Pell convergent to \(\sqrt3\), and the constant is too large to force a new continued-fraction phenomenon.

## 6. Why standard abc still cannot separate the primes

Apply ordinary integer \(abc\) to the primitive triple

\[
Vx+(a+b)=Uz.
\]

Because \(x,z\) are distinct primes and the triple is primitive,

\[
\operatorname{rad}(Vx(a+b)Uz)\ge xz.
\]

But \(x>U\), so

\[
xz>Uz,
\]

where \(Uz\) is the largest term. Thus even the inequality with exponent one and constant one already holds:

\[
Uz<\operatorname{rad}(Vx(a+b)Uz).
\]

No improvement in controlling the radicals of \(U,V,a+b\) changes this obstruction. The common large-prime product has been eliminated; what remains uncontrolled is the product of the two central primes themselves.

This pinpoints the height gap more precisely than “abc seems too weak.” A successful joint-height inequality must treat \(x\) and \(z\) as coupled outputs of one Pell tensor rather than charging their full product independently to the radical.

## 7. Nonlinear character and order attempt

The first residue escape also collapses inside the tensor. The FM38 identities imply

\[
\boxed{2z=x+a^2.}
\]

On the canonical branch, \(x\equiv1\pmod8\). Hence, if \(x\) is prime, \(z\) is automatically a quadratic residue modulo \(x\); combined with \(3z^2\equiv1\pmod x\), this makes 3 a quartic residue modulo \(x\). Those characters therefore contain no independent separation.

The multiplicative order on the \(z\)-side is also rigid but not contradictory. If \(m\) and \(z\) are odd primes on the canonical branch, then for \(\alpha=2+\sqrt3\in\mathbb F_z\),

\[
\alpha^{2m}=-1,
\]

and therefore \(\operatorname{ord}_z(\alpha)=4m\). This recovers \(4m\mid z-1\), a divisibility already visible in the half-index formulas. It does not constrain \(x\) enough.

Finite tests on the prime-\(x\), composite-\(z\) points \(m=25,121,361\) found that cubic and higher power-residue behavior varies; no uniform separator was inferred. This finite observation is not a theorem.

## 8. Exact surviving proof obligation

FM40 rules out two tempting shortcuts:

1. low quadratic/quartic character tests are identities in disguise;
2. ordinary \(abc\) remains vacuous even after perfect cancellation of the common Pell factor.

The next target is therefore a **coupled central-prime inequality** or an order/primitive-divisor theorem that charges the pair \((x,z)\) only once. A natural intermediate conjecture is:

> **Coupled Pell-output finiteness.** For a fixed nondegenerate real-quadratic unit and two nonassociate affine coordinate forms, simultaneous prime values along prime indices occur only finitely often, effectively.

An effective version specialized to the present Pell unit would reduce the terminal to a finite computation. It is independently meaningful as a simultaneous-prime-values problem for linear recurrences, but it is presently open and would close only this terminal branch, not the entire OPN problem.

## 9. Independent input and verification boundary

Gemini Milestones 975 and 980 were reviewed independently. Milestone 980 reports a pure-kernel Lean encoding of FM39's all-index strengthening, but its own accounting classifies modules after number 29 as statically audited and not remotely compiled. Its additional OPN statements remain bounded by \(N\le2\cdot10^{64}\) and slack/defect regimes. They do not close the unbounded global cancellation gap.

`verify_FM40_20261223.py` checks all tensor identities, the all-index gcd strengthening, the contraction, coefficient coprimalities, and the uniform height bounds for \(1\le n\le5000\). This is finite exact-integer verification, not formal proof. No novelty claim is made.

## Reproduction

```bash
python3 verify_FM40_20261223.py
```

Expected final line:

```text
all tensor, gcd, contraction, primitivity, and height assertions passed
```
