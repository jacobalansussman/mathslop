# The normalized fifth-cyclotomic square equation and the `P = 5` collapse (ES10)

Date: 2026-12-22  

Status: algebraic reduction checked exactly; Mordell--Weil data imported from LMFDB and not formally verified here

## 1. The equation

The CK7 singleton-root reduction produces, for an odd prime `P` and an integer `r > 1` with `P | r-1`, the normalized layers

$$
 F_j=\frac{\Phi_{P^j}(r)}P
     =\frac{\Phi_P\bigl(r^{P^{j-1}}\bigr)}P.
$$

In the composite branch there are `2e` such pairwise-coprime layers and

$$
 \prod_{j=1}^{2e}F_j=qZ^2.
$$

Thus exactly one layer can have nontrivial squarefree kernel; all the others are squares.  This note treats `P=5` by proving the following integer statement.

**Theorem (conditional only on the stated Mordell--Weil computation).** For every integer `t>1`,

$$
 \frac{t^4+t^3+t^2+t+1}{5}
$$

is not a square whenever it is an integer.  Equivalently,

$$
 \Phi_5(t)=5y^2
\tag{1}
$$

has no integer solution with `t>1`.

The integrality condition in the CK7 application is automatic because `5 | r-1`.

## 2. A rational map to an elliptic curve

Put `W=5y`.  Equation (1) becomes

$$
 W^2=5(t^4+t^3+t^2+t+1).
\tag{2}
$$

For `t\ne0`, define

$$
 U=t+t^{-1},\qquad V=W/t.
$$

Then

$$
 V^2=5(U^2+U-1).
\tag{3}
$$

The conic (3) contains `(U,V)=(2,5)`.  For `t\ne1`, hence `U\ne2`, let

$$
 s=\frac{V-5}{U-2}.
$$

Intersecting the line `V=5+s(U-2)` with the conic gives

$$
 U=\frac{2s^2-10s+15}{s^2-5}.
\tag{4}
$$

Since `t` is rational, so is

$$
 D=t-t^{-1},\qquad D^2=U^2-4.
$$

Substitution into (4) yields

$$
 \bigl(D(s^2-5)\bigr)^2
 =-5(2s-5)(4s^2-10s+5).
\tag{5}
$$

Write `z=D(s^2-5)`, `X=-40s`, and `Y=-40z`.  Then (5) is

$$
 E:\quad Y^2=X^3+200X^2+12000X+200000.
\tag{6}
$$

Finally

$$
 x=\frac{X+68}{4},\qquad y=\frac Y8
$$

gives the integral model

$$
 E_0:\quad y^2=x^3-x^2-83x-88.
\tag{7}
$$

This is LMFDB curve **200.d2** (Cremona **200d1**).  LMFDB reports that its isogeny class has rank zero and that this curve has torsion group `Z/2Z`.  The unique finite nonidentity rational point is therefore `(-8,0)`.  Source: <https://www.lmfdb.org/EllipticCurve/Q/200/d/2> and the class page <https://www.lmfdb.org/EllipticCurve/Q/200/d/>.

Every solution of (1) with `t>1` gives a finite point of (7), because `U\ne2`.  If that point is `(-8,0)`, then

$$
 -8=17-10s,
$$

so `s=5/2`.  Equation `y=-5z=0` gives `z=0`; because `s^2-5=5/4\ne0`, it follows that `D=0`, hence `t=\pm1`.  This contradicts `t>1`.  The identity point cannot occur because the displayed map has finite coordinates for `t\ne1`.  This proves the theorem subject to the LMFDB Mordell--Weil input.

## 3. Consequence for the CK7 composite branch

For `P=5`, every layer has the form

$$
 F_j=\frac{\Phi_5(t_j)}5,
 \qquad t_j=r^{5^{j-1}}>1.
$$

The theorem says that **every** `F_j` is nonsquare.  But CK7 says that among the `2e\ge2` pairwise-coprime layers in the composite branch, exactly one is `q` times a square and all remaining layers are squares.  These conclusions are incompatible.

**Corollary (same verification qualification).** The CK7 singleton-root composite-exponent branch

$$
 a+1=5^{2e}\qquad(e\ge1)
$$

cannot occur.

This is an infinite-family elimination.  It does not prove that odd perfect numbers do not exist, and it inherits all hypotheses of the CK7 singleton-root reduction.

## 4. Relation to the square-numerator obstruction

The unrestricted assertion that every normalized prime-cyclotomic numerator is nonsquare is false:

$$
 \frac{\Phi_3(313)}3=181^2.
$$

So the useful target is prime-by-prime or higher-layer rigidity, not a universal slogan.  EQ8 handled the higher `P=3` layers and RF9 removed the remaining `P=3` case.  ES10 now removes `P=5` completely.  The next square-numerator targets are therefore `P\ge7`; each fixed prime begins with the curve

$$
 y^2=\Phi_P(t)/P,
$$

whose genus grows with `P`.  The reciprocal involution should be applied before any brute-force attack.

## 5. Exact checks and unverified input

The companion checker verifies symbolically:

1. the conic quotient (3);
2. the line parametrization (4);
3. the cubic identity (5);
4. both Weierstrass changes of variables;
5. the image of the sole finite torsion point;
6. direct absence of integer solutions through `t=5,000,000` with `t\equiv1 (mod 5)`;
7. the already-known counterexample for `P=3`.

The finite search is only a regression test.  The proof uses LMFDB's rank-zero and torsion computation.  Those data were read independently during this run but were not recomputed in Sage/Magma and are not Lean-verified here.
