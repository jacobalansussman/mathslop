# The Pell shift tensor: an exact four-corner obstruction to linear separation

**Date:** 2026-12-23  
**Run:** FM39  
**Status:** unconditional Pell identities and gcd theorems; finite exact-integer checks; application to odd-perfect-number cancellation remains conditional on the earlier terminal reduction. General odd-perfect-number nonexistence remains open.

## 1. Why this calculation was made

FM38 proved that the canonical Pell terminal pair has a square-root-sized common factor

\[
\gcd(x_m-1,z_m-1)=3B_n,\qquad m=2n+1.
\]

The natural separation hope was that a transverse sign choice, such as
\(\gcd(x_m-1,z_m+1)\), might be uniformly bounded. That hope is false. The failure is not accidental: the four relevant shifted quantities form an exact rank-one integer tensor.

This identifies a precise gap in the global cancellation strategy. Any summary retaining only one signed pair can hide an equally large overlap in a transverse pair. The entire four-slot object must be retained.

## 2. Setup

Define

\[
A_j+B_j\sqrt3=(2+\sqrt3)^j.
\]

Let \(n\ge 1\), \(m=2n+1\), and abbreviate

\[
a=A_n,\quad b=B_n,\quad U=A_{n+1},\quad V=B_{n+1}.
\]

For the Pell terminal solution put

\[
x_m=\frac{3B_m-1}{2},\qquad z_m=\frac{A_m}{2}.
\]

The canonical prime-index branch isolated in FM37 has \(m\equiv1\pmod {12}\), so \(n\equiv0\pmod6\). The factorization identities below hold more generally; the clean gcd conclusions use \(6\mid n\).

## 3. Exact rank-one shift tensor

### Theorem 1 (four exact factorizations)

For every \(n\ge1\),

\[
\begin{aligned}
x_m-1&=3bU, & z_m-1&=3bV,\\
z_m+1&=aU, & x_m+2&=3aV.
\end{aligned}
\]

Equivalently,

\[
\boxed{
\begin{pmatrix}
x_m-1 & z_m-1\\
z_m+1 & (x_m+2)/3
\end{pmatrix}
=
\begin{pmatrix}3b\\a\end{pmatrix}
\begin{pmatrix}U&V\end{pmatrix}.}
\]

Thus this integer matrix has rank one, and

\[
(x_m-1)(x_m+2)=3(z_m-1)(z_m+1).
\]

The last equation is just the terminal equation
\(x_m^2+x_m+1=3z_m^2\) rewritten, but the outer-product factorization records substantially more divisibility information.

### Proof

The first two identities are the FM38 half-index formulas. For the other two, use
\(U=2a+3b\), \(V=a+2b\), and \(a^2-3b^2=1\). The addition formulas give

\[
A_{2n+1}=aU+3bV,\qquad B_{2n+1}=aV+bU.
\]

Then

\[
2aU-A_{2n+1}=aU-3bV=2(a^2-3b^2)=2,
\]

so \(z_m+1=aU\). Likewise

\[
2aV-B_{2n+1}=aV-bU=a^2-3b^2=1,
\]

which gives \(x_m+2=3aV\). ∎

## 4. Exact cyclic gcd tensor

### Theorem 2 (four large edge gcds)

If \(6\mid n\), then

\[
\begin{aligned}
\gcd(x_m-1,z_m-1)&=3b,\\
\gcd(x_m-1,z_m+1)&=U,\\
\gcd\!\left(z_m-1,\frac{x_m+2}{3}\right)&=V,\\
\gcd\!\left(z_m+1,\frac{x_m+2}{3}\right)&=a.
\end{aligned}
\]

In the unnormalized third corner,

\[
\gcd(z_m-1,x_m+2)=3V.
\]

All four displayed Pell factors grow like \((2+\sqrt3)^n\), hence all are of square-root scale relative to the terminal coordinates, which grow like \((2+\sqrt3)^{2n+1}\).

### Proof

Consecutive Pell vectors are primitive:

\[
\gcd(a,b)=\gcd(U,V)=1.
\]

For \(6\mid n\), the elementary parity and modulo-three cycles give

\[
\gcd(a,3b)=1,\qquad \gcd(U,3V)=1.
\]

Apply these coprimalities to the four outer-product entries. For example,

\[
\gcd(3bU,aU)=U\gcd(3b,a)=U,
\]

and the other three formulas follow identically. ∎

## 5. Exact counterexample to the transverse-boundedness hope

The proposed transverse estimate

\[
\gcd(x_m-1,z_m+1)=O(1)
\]

is false even on the canonical progression \(m\equiv1\pmod{12}\). In fact the gcd is exactly \(A_{n+1}\), an exponentially growing square-root-scale quantity.

The first three canonical rows are:

| \(m\) | \(3B_n\) | \(A_{n+1}\) | \(3B_{n+1}\) | \(A_n\) |
|---:|---:|---:|---:|---:|
| 13 | 2340 | 5042 | 8733 | 1351 |
| 25 | 6322680 | 13623482 | 23596563 | 3650401 |
| 37 | 17083879020 | 36810643322 | 63757904493 | 9863382151 |

These are precisely the four unnormalized edge gcds around the shift tensor.

## 6. ATG / information-preservation interpretation

This is a concrete transfer of the recursive-ATG principle: separate linear summaries lose the coupling, whereas the joint object exposes it as a rank-one outer product. But here the joint rank test does **not** produce a contradiction. It vanishes identically.

That matters for the global proof architecture:

1. A one-corner overlap bound is coordinate-dependent and cannot control cancellation uniformly.
2. Adding the transverse corner does not create independent height: it recovers the second factor of the same rank-one Pell tensor.
3. Recursive crossing or common-span tests applied only to these four linear shifts will keep rediscovering the Pell norm identity. They cannot by themselves separate the two central primality requirements.
4. The next invariant must escape the rank-one ideal—most plausibly a nonlinear primitive-divisor, residue-order, or local-height condition that uses the primality of both **central** entries \(x_m,z_m\), rather than only factorizations of neighboring shifts.

In plainer language: the large common factors were not an unlucky choice of signs. They are the four sides of one exact arithmetic rectangle. The rectangle is beautifully rigid, but rigidity is not yet incompatibility.

## 7. Relation to the newest Gemini handoffs

The independently produced Milestones 950 and 955 were reviewed as optional input. Their Pell portions reproduce FM38's half-index bridge and exact \(p\)-adic valuation law. The new four-corner tensor above is not stated in those handoffs. Their broader Fermat-label results are bounded-size or bounded-defect structural results and do not close the present unbounded global gap. Their claimed Lean modules beyond the first 29 remain described as statically audited but not remotely compiled; nothing here treats them as formal verification.

## 8. Verification boundary

`verify_FM39_20261223.py` checks, using Python exact integers, all four factorizations, the determinant identity, required coprimalities, the normalized and unnormalized gcd formulas, and several opposite-corner small-gcd identities for

\[
1\le k\le2000,\qquad n=6k,\qquad m=12k+1.
\]

The calculation is evidence and regression protection, not a formal proof. The proofs above are elementary integer arguments. No novelty claim is made.

## 9. Open proof obligation after FM39

Prove a **rank-one escape lemma**: under the exact tensor factorization and the canonical index restrictions, simultaneous primality of \(x_m\) and \(z_m\) forces a nonlinear condition that fails uniformly for every \(m>17\) (or, more modestly, forces a uniform loss in the global valuation budget).

Any proposed escape lemma must be tested against the known prime-central but nonsimultaneous points, and it must not repackage the determinant-zero identity as apparent new information.

That is now the sharp local separation problem.

## Reproduction

```bash
python3 verify_FM39_20261223.py
```

Expected final line:

```text
all exact identities and gcd assertions passed
```
