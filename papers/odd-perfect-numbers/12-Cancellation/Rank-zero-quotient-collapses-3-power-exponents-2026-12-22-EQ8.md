# Rank-zero quotient collapses the composite (3)-power exponent branch (EQ8)

Date: 2026-12-22  

Status: exact algebra checked locally; Mordell--Weil input independently reported by LMFDB, not formally verified here

## 1. Starting point

CK7 reduced the composite exponent in the SR6 terminal system to

$$
n=a+1=P^{2e}
$$

for an odd prime (P\mid r-1).  Its normalized cyclotomic layers

$$
F_j=\frac{\Phi_{P^j}(r)}{P}\qquad(1\le j\le 2e)
$$

are pairwise coprime and obey

$$
\prod_{j=1}^{2e}F_j=qZ^2.
$$

Consequently exactly one layer can have nontrivial squarefree kernel; every other layer must be a square.  CK7 also found that the tempting pointwise assertion “every layer is nonsquare” is false at (P=3,j=1,r=313).

The purpose of this note is to prove that the failure is confined to the first layer: every normalized (3)-power layer (F_j) with (j\ge2) is nonsquare.  This collapses (3^{2e}) to (3^2).

## 2. The genus-two equation and its reciprocal quotient

Consider

$$
\frac{t^6+t^3+1}{3}=z^2,
\tag{2.1}
$$

or, with (w=3z),

$$
C:\quad w^2=3(t^6+t^3+1).
\tag{2.2}
$$

The reciprocal polynomial gives the involution

$$
\iota(t,w)=\left(t^{-1},\frac{w}{t^3}\right).
$$

For (t\ne0), define the invariant functions

$$
u=t+t^{-1},\qquad v=\frac{w(t-1)}{t^2}.
$$

Direct expansion gives

$$
v^2=3(u-2)(u^3-3u+1).
\tag{2.3}
$$

For (t\ne1), put

$$
T=\frac1{u-2},\qquad Y=\frac{v}{(u-2)^2}.
$$

Then (2.3) becomes

$$
Y^2=9T^3+27T^2+18T+3.
\tag{2.4}
$$

Finally, with

$$
X=9T+9,\qquad V=9Y,
$$

we obtain the elliptic curve

$$
E:\quad V^2=X^3-81X+243.
\tag{2.5}
$$

Thus every rational solution of (2.1) with (t\ne1) supplies a finite rational point on (E).  In terms of (t,z), the (X)-coordinate is

$$
X=9\frac{t^2-t+1}{(t-1)^2}.
$$

## 3. Mordell--Weil input

The LMFDB identifies (2.5) as curve **1296.k1** (Cremona **1296f2**) and reports

$$
\operatorname{rank}E(\mathbb Q)=0,
\qquad E(\mathbb Q)_{\rm tors}=0.
$$

Therefore (E(\mathbb Q)=\{O\}).  Since a solution with (t\ne1) would map to a finite rational point, none exists.  The exceptional value (t=1) gives (z=\pm1).

### Theorem EQ8.1

For positive integers (t,z),

$$
t^6+t^3+1=3z^2
$$

holds only for (t=z=1) (with either sign allowed for an integral (z)).  Equivalently,

$$
\frac{t^6+t^3+1}{3}
$$

is not a square for every integer (t>1).

The algebraic map to (E) was independently rederived and checked in this run.  The rank-zero/trivial-torsion assertion is an external exact database result; it was not recomputed from a descent certificate or checked in Lean here.

## 4. Application to all higher (3)-power layers

For (j\ge2),

$$
F_j=\frac{\Phi_{3^j}(r)}3
=\frac{r^{2\cdot3^{j-1}}+r^{3^{j-1}}+1}{3}.
$$

Set (t=r^{3^{j-2}}).  Then

$$
F_j=\frac{t^6+t^3+1}{3}.
$$

Hence EQ8.1 gives:

### Corollary EQ8.2

For every integer (r>1), every normalized layer

$$
F_j=\Phi_{3^j}(r)/3
$$

with (j\ge2) is nonsquare.

This is uniform in both (r) and the layer index (j).

## 5. Collapse of the CK7 (P=3) branch

Suppose CK7's pure-kernel branch has (P=3) and (n=3^{2e}).  If (e\ge2), then both (F_2) and (F_3) occur.  By Corollary EQ8.2 both are nonsquares.  But pairwise coprimality and

$$
\prod_{j=1}^{2e}F_j=qZ^2
$$

allow only one nonsquare layer.  Contradiction.

### Corollary EQ8.3

The composite (P=3) exponent branch necessarily has

$$
n=9.
$$

The surviving exact system is

$$
\frac{r^2+r+1}{3}=A^2,
\qquad
\frac{r^6+r^3+1}{3}=qB^2,
\qquad
\frac{q+1}{2}=r^bY^2,
\tag{5.1}
$$

with the existing SR6/CK7 coprimality and primality conditions.  In particular, the unique exceptional squarefree kernel (q) is forced into the second layer.

## 6. What this says about the global cancellation program

This is a concrete success for the “retain joint constraints, then quotient by symmetry” strategy:

1. A single congruence summary cannot decide (2.1); the solution (t=1) reappears modulo every finite collection of moduli.
2. The reciprocal symmetry lowers the genus-two blockage to an elliptic quotient.
3. The quotient has no finite rational points, so the local-looking square condition is globally impossible.
4. Substitution (t=r^{3^{j-2}}) recursively transfers the same obstruction to every higher layer at once.

The analogous target for a general odd prime (P) is now clear:

$$
\frac{\Phi_{P^2}(t)}P \ne \square\qquad(t>1).
\tag{6.1}
$$

If (6.1) can be proved for a given (P), then all layers (F_j) with (j\ge2) are nonsquare by the substitution (t=r^{P^{j-2}}), and the same pairwise-coprime argument collapses (P^{2e}) to (P^2).  For (P=3), the reciprocal quotient is elliptic and rank zero.  For (P\ge5), the quotient has higher genus and is the next arithmetic-geometric obstruction.

## 7. Verification and prior-art qualifications

### Checked locally in `verify_rank_zero_layer_20261222_EQ8.py`

- all polynomial identities in the quotient map;
- the Weierstrass transformation to (2.5);
- the layer substitution for sampled and symbolic indices;
- exhaustive absence of positive solutions to (2.1) for (2\le t\le10^6);
- the combinatorial deduction (e\ge2\Rightarrow) at least two forced nonsquare layers.

### External inputs not independently recomputed here

- LMFDB curve 1296.k1 has rank (0) and trivial torsion;
- CK7 pairwise coprimality of the normalized layers and the pure-kernel product identity;
- SR6 and CK7's reductions leading to this branch.

### Prior art / novelty

After deriving the quotient, a targeted search found an existing public repository (`emw-mixed-powerful-triplets`) explicitly stating that (t^6+t^3+1=3w^2) has only (t=1), via the same LMFDB rank-zero quotient.  Therefore neither the Diophantine theorem nor the quotient should be claimed as new.  The project-specific consequence EQ8.3—the collapse of the CK7 (P=3) exponent branch to (n=9)—is a new synthesis within these notes, but no literature-wide novelty claim is made.

## 8. Sources

- LMFDB, elliptic curves of conductor 1296; row 1296.k1 / Cremona 1296f2: https://www.lmfdb.org/EllipticCurve/Q/1296/
- Public prior-art implementation mentioning this exact reduction: https://github.com/berkay-yueksel-sayim/emw-mixed-powerful-triplets
- OEIS A028231, solutions of $(x^2+x+1)/3=\square$: https://oeis.org/A028231

## 9. Remaining proof obligations

1. Produce an independently checkable descent/rank certificate for (E:V^2=X^3-81X+243), or formalize the needed Mordell--Weil fact.
2. Attack the surviving (n=9) system (5.1), where (F_1) is square and (F_2=qB^2).
3. Investigate (6.1) for (P=5) as the next smallest general-prime quotient.
4. Keep the prime-(n) branch separate; EQ8 does not address it.

No general nonexistence theorem for odd perfect numbers is claimed.
