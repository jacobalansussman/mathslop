# Component valuations and descent for the cubic denominator bound

Research note · 20 December 2026 · For independent review

## 1. Scope and status

For an odd deficient square (m>1), write

\[
 \frac{\sigma(m)}m=\frac UD,\qquad (U,D)=1,\qquad
 R=\operatorname{rad}(m),\qquad H=\frac mR.
\]

The proposed cubic inequality is

\[
 H\le C D^3,qquad C=10^{16}. \tag{1}
\]

This note gives two unconditional lemmas and one exact finite experiment. The first lemma turns reduction of a square exponent by two into an exact denominator formula. The second restricts the (p)-adic valuation of (q+1) when a prime (q) is supplied by a component (sigma(p^{2h})). In the branch (N=mq) of a hypothetical odd perfect number, it forces a repeated shared factor larger than (sqrt{2q/3}).

The calculation finds no counterexample to the stronger constant-one inequality through (m\le10^{14}). This is finite evidence only. Nothing here proves (1), excludes odd perfect numbers, or establishes novelty. A targeted public search did not locate the exact valuation statement, but that search is not a priority certificate.

## 2. Exact descent after lowering one exponent

Let (p^a\parallel m), where (a\ge2) is even, and put (m_-=m/p^2). Set

\[
 A_p=p^2\sigma(p^{a-2}),\qquad B_p=\sigma(p^a),
\]

with the convention (sigma(p^0)=1). Then

\[
 \frac{I(m_-)}{I(m)}=\frac{A_p}{B_p}. \tag{2}
\]

The two integers in (2) are coprime. Indeed (p\nmid B_p), and

\[
 \gcd(\sigma(p^{a-2}),\sigma(p^a))
 =\sigma\!\left(p^{\gcd(a-1,a+1)-1}\right)=1,
\]

because (a) is even. Put

\[
 c_p=\gcd(U,B_p),\qquad h_p=\gcd(D,A_p).
\]

Cross-cancellation in the product of the two reduced fractions gives the exact formula

\[
 \boxed{D(m_-)=\frac{D B_p}{c_p h_p}.} \tag{3}
\]

To check that no cancellation is missing, any prime in both (c_p) and (h_p) would divide both (U,D) or both (A_p,B_p). The same four coprimalities show prime by prime that the full gcd of (UA_p) and (DB_p) is (c_ph_p).

For a fixed (C>0), define the failure margin

\[
 F_C(m)=\frac{H(m)}{C D(m)^3}.
\]

Let (lambda_p=1) when (a=2), and (lambda_p=2) when (a\ge4). The radical loses (p) only in the first case, so

\[
 \boxed{F_C(m_-)=\frac{F_C(m)}{p^{\lambda_p}}
 \left(\frac{c_p h_p}{B_p}\right)^3.} \tag{4}
\]

Deficiency passes to divisors, and (m_-) remains a square. Consequently, if (m) is a smallest violation of (1) under divisibility, then for every (p^a\parallel m)

\[
 \boxed{c_p h_p<p^{\lambda_p/3}B_p.} \tag{5}
\]

Conversely, a component violating (5) produces a smaller violation by (4). Thus (5) is a local necessary condition for a minimal counterexample. For an exact square component (p^2\parallel m), it reads

\[
 \gcd(U,p^2+p+1)\,p^{\min(2,v_p(D))}
 <p^{1/3}(p^2+p+1). \tag{6}
\]

This directly limits how much of a square component can cancel simultaneously into the numerator and denominator.

## 3. A valuation bound for a supplied prime

**Lemma.** Let (p,q) be odd primes and (h\ge1). If

\[
 q\mid\sigma(p^{2h}),
\]

then

\[
 \boxed{v_p(q+1)\le h-1.} \tag{7}
\]

**Proof.** Suppose (d=v_p(q+1)\ge h), and write

\[
 S=\sigma(p^{2h})=kq,\qquad x=p^h,\qquad
 T=1+p+\cdots+p^{h-1}.
\]

Since (q\equiv-1\pmod{x}) and (S\equiv T\pmod{x}), we have

\[
 k\equiv-T\pmod{x}. \tag{8}
\]

Also (q\ge2x-1), since (q) is odd and (x\mid q+1).

For (p\ge5), the least positive representative in (8) is (x-T>x(p-2)/(p-1)). Hence

\[
 kq>(x-T)(2x-1)>\frac{p x^2}{p-1}>S.
\]

The middle inequality follows from

\[
 (p-2)(2x-1)>px,
\]

equivalently ((p-4)x>p-2). This is true for (p\ge5) and (x\ge p), giving a contradiction.

It remains to take (p=3). Here (T=(x-1)/2), so the least positive residue in (8) is (r=(x+1)/2). If (h) is odd, then (r) is even while (k) is odd. Thus (k\ge r+x=(3x+1)/2), and multiplying by (q\ge2x-1) exceeds (S=(3x^2-1)/2). If (h) is even, then (r) is odd. The option (k=r) is impossible because

\[
 S=(3x-3)r+1.
\]

Parity in (8) then forces (k\ge r+2x=(5x+1)/2), again making (kq>S). This completes the proof.

## 4. Consequence for the shared part of a hypothetical odd perfect number

Assume (N=mq) is odd perfect, where the Euler prime (q) occurs to the first power and (m) is a square. Then

\[
 \frac{\sigma(m)}m=\frac{2q}{q+1},\qquad
 D(m)=\frac{q+1}{2},\qquad
 g=\gcd(m,\sigma(m))=\frac{2m}{q+1}. \tag{9}
\]

Some component (p^{2h}\parallel m) supplies (q). By (7), the exponent of (p) in (D(m)) is at most (h-1). Therefore (p^{h+1}\mid g), and

\[
 \frac g{\operatorname{rad}(g)}\ge p^h. \tag{10}
\]

Since

\[
 q\le\sigma(p^{2h})<\frac32p^{2h},
\]

we obtain the unconditional local-overlap bound

\[
 \boxed{\frac{\gcd(m,\sigma(m))}
 {\operatorname{rad}(\gcd(m,\sigma(m)))}
 >\sqrt{\frac{2q}{3}}.} \tag{11}
\]

For (h=1), (7) says the base (p) of an exact square component supplying (q) is absent from (D(m)), so (p^2\mid g). Formula (11) concerns the Euler-exponent-one branch. It does not assume that (q) is the largest prime of (N).

## 5. Exact finite experiment at constant one

The checker enumerates every odd root

\[
 3\le r\le10^7,
\]

factors it by an exact smallest-prime-factor sieve, sets (m=r^2), and evaluates (sigma(m),R,H,D) by integer arithmetic. Exactly 4,919,917 of these squares are deficient. Since every square has odd divisor sum, all are in the parity domain (4\nmid\sigma(m)).

No input has (H>D^3). Only two records occur for the ratio (H/D^3):

| root (r) | (D(r^2)) | exact ratio (H/D^3) |
|---:|---:|---:|
| 3 | 9 | (3/729) |
| 2379 | 61 | (2379/226981) |

Thus

\[
 \boxed{H(m)\le\frac{2379}{61^3}D(m)^3
 <0.010482D(m)^3} \tag{12}
\]

for every enumerated deficient odd square (m\le10^{14}).

The extremal root factors as (2379=3\cdot13\cdot61). Its data are

\[
 m=5659641,\quad
 \sigma(m)=8999757=3^2\cdot13^2\cdot61\cdot97,
 \quad D(m)=61.
\]

This is a useful obstruction model rather than a near-counterexample. Its ratio is still almost two orders of magnitude below one. Deleting any of its three square components drops the ratio, in agreement with the descent formula.

Run

```text
python3 -B verify_component_valuation.py
```

The saved output is `component-valuation.log`. The calculation uses no floating-point comparisons for the theorem or the record search. Decimal values are display only.

## 6. What remains open

1. The valuation lemma controls the base of a component supplying the Euler prime. It does not control all primes supplying one another inside (m).
2. The overlap lower bound (11) has no incompatible upper bound. A large repeated shared part is precisely what the denominator approach already allows.
3. The local descent condition (5) is exact, but no proof shows that every hypothetical violation contains a component that reverses the inequality.
4. A promising next step is to apply (5) simultaneously to the sources of the largest numerator primes. The product of the cross-gcds (c_p) is constrained by the valuation of (U), while the product of the (h_p) is constrained by (D). This may prevent every component from satisfying (5) at once.

