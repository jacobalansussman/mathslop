# The normalized seventh-cyclotomic square equation has a rank-zero quotient (EQ11)

Date: 2026-12-22  

Status: exact algebra checked independently; the decisive Mordell--Weil computation is imported from LMFDB and is not Lean-verified here

## 1. Result

Let

$$
 \Phi _7(t)=t^6+t^5+t^4+t^3+t^2+t+1.
$$

**Theorem (conditional only on the stated Mordell--Weil computation).** The equation

$$
 \Phi _7(t)=7y^2                                             \tag{1}
$$

has no integer solution with `t>1`. Consequently, whenever `t>1` and
`t\equiv1\pmod 7`, the integer `\Phi_7(t)/7` is not a square.

The proof does not require a Chabauty calculation on the genus-two curve.  Its
second elliptic quotient has no affine rational points.

## 2. Reciprocal genus-two model

Assume (1) and put

$$
 s={t-1\over t+1},\qquad k={56y\over(t+1)^3}.
$$

Direct expansion gives

$$
 k^2=7(s^6+21s^4+35s^2+7).                                  \tag{2}
$$

For `t>1`, `s` is nonzero.  Use the second elliptic quotient of the even
sextic by setting

$$
 u={1\over s^2},\qquad v={k\over s^3}.
$$

Then

$$
 v^2=49u^3+245u^2+147u+7.                                   \tag{3}
$$

Put `X=49u` and `W=49v`.  Equation (3) becomes

$$
 W^2=X^3+245X^2+7203X+16807.                                \tag{4}
$$

Finally let

$$
 X=4x-83,\qquad W=8z.
$$

After division by 64, (4) becomes

$$
 E:\quad z^2=x^3-x^2-800x+8359.                             \tag{5}
$$

This is LMFDB curve **784.c1** (Cremona **784d1**).  LMFDB reports

$$
 E(\mathbb Q)=0:
$$

the Mordell--Weil rank is zero and the torsion subgroup is trivial.  See
<https://www.lmfdb.org/EllipticCurve/Q/784/c/1>.

But every solution of (1) with `t>1` supplies the finite rational point

$$
 x={49/s^2+83\over4},\qquad z={49k\over8s^3}
$$

on (5).  The identity of an elliptic curve is the point at infinity, so a
curve with trivial rational Mordell--Weil group has no such affine point.
This is a contradiction.

The excluded value `s=0` is precisely `t=1`, which gives the known boundary
solution `\Phi_7(1)=7`.

## 3. Checking the twist

The point $(7,56)$ lies on the untwisted cubic $Y^2=x^3+35x^2+147x+49$. The original square equation gives

$$
7v^2=x^3+35x^2+147x+49. \tag{6}
$$

The relevant curve is the quadratic twist by 7. Its integral model is (4), with minimal model (5). A point on the untwisted cubic does not establish positive rank on this twist.

## 4. Consequence for the CK7 composite branch

In the CK7 singleton-root composite branch with `P=7`, the pairwise-coprime
layers are

$$
 F_j={\Phi_7(r^{7^{j-1}})\over7}\qquad(1\le j\le2e).
$$

CK7 requires exactly one layer to be a fixed prime times a square and every
other layer to be a square.  The theorem above says every layer is nonsquare.
Since `2e\ge2`, these statements are incompatible.

**Corollary (with the same verification qualification).** The CK7
singleton-root composite-exponent branch

$$
 a+1=7^{2e}\qquad(e\ge1)
$$

cannot occur.

Together with the earlier `P=3` and `P=5` arguments, the first three odd
prime-power exponent bases in this reduced branch are now excluded.  This is
not a proof that odd perfect numbers do not exist; it applies only after all
the hypotheses of the singleton-root/CK7 reduction have been established.

## 5. Verification boundary

The companion checker verifies with exact symbolic arithmetic:

1. the reciprocal identity (2);
2. the quotient equation (3);
3. both changes of Weierstrass variables;
4. the invariants of (4) and (5), including the factor `2^12` in their
   discriminants and `j=12544`;
5. the distinction between the untwisted cubic and the relevant 7-twist;
6. direct absence of integer solutions for `1<t\le200000` as a regression
   test.

The assertion that $E(\mathbb Q)$ is trivial uses the LMFDB rank and torsion computation. The checker does not establish it. No formal verification or priority claim is made.
