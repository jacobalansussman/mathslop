# Discriminant-resultant pressure conservation in the P=11 descent (DR15)

Date: 2026-12-22  

Status: unconditional consequence of CQ13/TR14; exact symbolic checks supplied; general OPN nonexistence remains open

## 1. Main result

Retain the notation of CQ13 and TR14.  A putative solution of

$$
 \Phi_{11}(t)=11y^2,\qquad a=(t-1)/2,\quad b=(t+1)/2,
$$

produces an algebraic integer `delta` in the real cyclic quintic field
`K=Q(theta)` satisfying

$$
 \delta^2-b^2=a^2/\theta,
$$

and a monic quintic

$$
 f(T)=N_{K/\mathbb Q}(T-\delta)
     =T^5+c_1T^4+c_2T^3+c_3T^2+c_4T+c_5.              \tag{1}
$$

TR14 compressed every prime power dividing `a` into one of the six trace
channels `c_1-jb`, `j in {+/-1,+/-3,+/-5}`.  This run applies the recursion
to that six-channel obstruction itself.

There are two complementary joint invariants:

- `Disc(f)`, measuring collisions between conjugates with the **same** local
  sign;
- `Res(f(T),f(-T))`, measuring collisions between conjugates with
  **opposite** local signs.

For every odd unramified prime `ell | a`, these two pressures split an exact
fixed exponent, independently of which of the six channels `ell` occupies.
More precisely, if `e=v_ell(a)` and the trace channel is `j`, then

$$
\begin{aligned}
 v_\ell(\operatorname{Disc}f)&=e(j^2+15),\\
 v_\ell(\operatorname{Res}(f(T),f(-T)))&=e(25-j^2),\\
 v_\ell(\operatorname{Disc}f)+v_\ell(\operatorname{Res})&=40e.
                                                               \tag{2}
\end{aligned}
$$

The weights by channel are therefore

| trace channel `j` | discriminant pressure | resultant pressure | total |
|---:|---:|---:|---:|
| `+/-5` | `40e` | `0` | `40e` |
| `+/-3` | `24e` | `16e` | `40e` |
| `+/-1` | `16e` | `24e` | `40e` |

The channel choice can move pressure between the two invariants, but cannot
erase or enlarge it.  This is a prime-count-independent exact conservation
law.

## 2. Proof of the local pressure law

Fix an odd prime `ell != 11` with `e=v_ell(a)>0`, and fix a prime ideal
`q | ell`.  As in TR14, among the five conjugates of `delta`, let `k` be
congruent to `+b` modulo `q^(2e)` and the other `5-k` congruent to `-b`.
The trace channel is

$$
 j=5-2k.                                                   \tag{3}
$$

Within the `+b` group and within the `-b` group, every conjugate difference
is divisible by `q^(2e)`.  There are

$$
 m(k)={k\choose2}+{5-k\choose2}={j^2+15\over4}             \tag{4}
$$

such unordered pairs.  Since every difference is squared in the
discriminant and `ell` is unramified,

$$
 v_\ell(\operatorname{Disc}f)\ge 2(2e)m(k)=e(j^2+15).      \tag{5}
$$

For the resultant, write the conjugates as `delta_i`.  Up to sign,

$$
 \operatorname{Res}(f(T),f(-T))
   =\prod_{i,j}(\delta_i+\delta_j).                         \tag{6}
$$

An ordered pair contributes when its two signs are opposite.  There are
`2k(5-k)` such ordered pairs, and each sum is divisible by `q^(2e)`.
Consequently

$$
 v_\ell(\operatorname{Res})
 \ge 2e\,2k(5-k)=e(25-j^2).                                \tag{7}
$$

Equations (5) and (7) first prove the corresponding lower bounds, since

$$
 {j^2+15}+(25-j^2)=40.
$$

Combinatorially, same-sign and opposite-sign pairs partition all ten
unordered pairs of five conjugates.  Section 4 proves that their total lower
bound is the exact available valuation, upgrading both inequalities to the
equalities in (2).

## 3. Large index forced in the monogenic order

The element `delta` is not rational, hence generates the prime-degree field
`K`.  Let

$$
 I=[\mathcal O_K:\mathbb Z[\delta]].
$$

Since `Disc(K)=11^4`,

$$
 \operatorname{Disc}(f)=11^4 I^2.                         \tag{8}
$$

Therefore, for every odd `ell != 11` dividing `a`, the exact valuation is

$$
 \boxed{v_\ell(I)= {j^2+15\over2}e.}                      \tag{9}
$$

In particular:

- an inert prime has only channels `j=+/-5`, so `v_ell(I)=20e`;
- split channels `+/-1`, `+/-3`, and `+/-5` give respectively `8e`, `12e`,
  and `20e`.

If `A_in` is the product of all odd inert prime powers other than 11 in
`a`, and `A_sp` is the analogous split product, then

$$
 \boxed{A_{\rm sp}^{8}A_{\rm in}^{20}\mid I.}            \tag{10}
$$

This is substantially stronger than the trace divisibility alone.  It says
that a hypothetical solution must generate an extraordinarily nonmaximal
order, with a lower bound uniform in the number of prime factors.

## 4. Exact global conservation identity

Let

$$
 q(S)=S^5-15a^2S^4+42a^4S^3-30a^6S^2+5a^8S-a^{10}/11
$$

and `E(T)=q(T^2-b^2)=-f(T)f(-T)`.  Direct discriminant calculation gives

$$
 \operatorname{Disc}(E)
 ={2^{90}a^{80}\over11^9}
 \left(a^{10}+55a^8b^2+330a^6b^4+462a^4b^6+165a^2b^8+11b^{10}\right).
$$

The parenthesis equals `Phi_11(t)=11y^2`, so

$$
 \boxed{\operatorname{Disc}(E)
 =\left({2^{45}a^{40}y\over11^4}\right)^2.}               \tag{11}
$$

The discriminant of a product gives

$$
 \sqrt{\operatorname{Disc}(E)}
 =\operatorname{Disc}(f)\,
  \left|\operatorname{Res}(f(T),f(-T))\right|.             \tag{12}
$$

There is also an exact square factorization of the resultant:

$$
 \operatorname{Res}(f(T),f(-T))=32c_5H^2,                 \tag{13}
$$

where

$$
\begin{aligned}
H={}&c_1^2c_4^2+c_1c_2^2c_5-c_1c_2c_3c_4-2c_1c_4c_5\\
   &-c_2c_3c_5+c_3^2c_4+c_5^2.
\end{aligned}
$$

Taking norms in `theta*delta^2=a^2+theta*b^2` gives

$$
 11N(\delta)^2=11y^2.
$$

Since `c_5=-N(delta)`, one already has

$$
 \boxed{|c_5|=y.}                                         \tag{14}
$$

Combining (8), (11)--(14) now yields the stronger exact factorization

$$
 \boxed{I\,|H|={2^{20}a^{20}\over11^4}.}                  \tag{15}
$$

For an odd `ell != 11` dividing `a`, `ell` does not divide `y`: reducing
`Phi_11(t)=11y^2` modulo `ell` with `t=1 (mod ell)` gives `y^2=1 (mod ell)`.
Thus (15) says

$$
 v_\ell(I)+v_\ell(H)=20e.                                 \tag{16}
$$

The lower bounds from Section 2 are respectively
`(j^2+15)e/2` and `(25-j^2)e/2`; they already sum to `20e`.
Hence both are equalities.  The absolute value of the trace multiplier is determined by
`(v_ell(I),v_ell(H))`:

| channel | `v_ell(I)/e` | `v_ell(H)/e` |
|---:|---:|---:|
| `+/-5` | 20 | 0 |
| `+/-3` | 12 | 8 |
| `+/-1` | 8 | 12 |

At the ramified prime 11, if `e=v_11(a)`, the same calculation with
`v_p(11)=5` gives `v_11(I)=20e-4` and `v_11(H)=0`.  At 2 the exact total is
`v_2(I)+v_2(H)=20e+20`; this note does not claim a separate exact split.

## 5. Transfer from the new pair-cuts work

The draft `Pair-cuts.pdf` proposes that edgewise cut constraints can sometimes
be combined without a loss depending on the number of sites.  That theorem
does not directly apply to algebraic norms.  Its useful structural lesson is
to retain complementary pair tests rather than repeatedly projecting to one
linear summary.

Here the transfer becomes exact: the discriminant records same-sign pairs,
the reflected resultant records opposite-sign pairs, and these two classes
partition every pair of conjugates.  The constant `40e` in (2) is the
arithmetic analogue of a complete fractional pair cover.  No tensor-rank
claim is imported into the number-theoretic proof.

## 6. What remains open

DR15 defeats one form of the cancellation obstruction: switching among the
six trace channels cannot change total pair pressure, and the transfer is
recorded exactly by the two integers `I` and `H`.  A contradiction still
needs one of the following:

1. a bound on `I` or `H` separately that conflicts with their exact product
   (15);
2. a proof that the exact channel valuation vectors cannot arise from the
   five coefficient equations from TR14 with `b=a+1`;
3. a recursive third invariant that prevents the required transfer between
   the order index `I` and the reflected-pair factor `H`.

The most economical next target is (2): reduce the full coefficient vector
in each exact channel and search for an invariant whose valuation is bounded
on both the `I` and `H` sides.  No claim is made here that this final descent
has been completed.

## 7. Verification and external-input boundary

The checker verifies the discriminant formula, the resultant square
factorization, the product-discriminant identity on exact samples, the
channel weights, and splitting regressions.  It is not a Lean proof and does
not verify the class-number descent in CQ13.

General odd-perfect-number nonexistence remains open.

No novelty claim is made pending specialist prior-art review.
