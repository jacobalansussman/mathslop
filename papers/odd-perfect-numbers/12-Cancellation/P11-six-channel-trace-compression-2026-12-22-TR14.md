# Six-channel trace compression for the cyclic-quintic square descent (TR14)

Date: 2026-12-22  

Status: unconditional consequence of CQ13; exact symbolic checks supplied; no proof of odd-perfect-number nonexistence

## 1. Result of this run

Continue with a putative solution of

$$
 \Phi_{11}(t)=11y^2,\qquad t>1\text{ odd},
$$

and put

$$
 a=(t-1)/2,\qquad b=(t+1)/2.
$$

The previous GD12 and CQ13 reductions give `660 | a`, `b=a+1`, and an
algebraic integer `delta` in the real cyclic quintic field

$$
 K=\mathbb Q(\theta),\qquad
 h(\theta)=0,
$$

where

$$
 h(Z)=Z^5-55Z^4+330Z^3-462Z^2+165Z-11,
$$

such that

$$
 \delta^2-b^2={a^2\over\theta}.                         \tag{1}
$$

Define the monic norm polynomial

$$
 f(T)=N_{K/\mathbb Q}(T-\delta)
     =T^5+c_1T^4+c_2T^3+c_3T^2+c_4T+c_5\in\mathbb Z[T]. \tag{2}
$$

The main new conclusion is the uniform divisibility theorem

$$
 \boxed{
 {a^2\over2}\ \Big|\quad
 (c_1^2-b^2)(c_1^2-9b^2)(c_1^2-25b^2).}                \tag{3}
$$

More precisely, every prime power in `a` is assigned to one of only six
linear trace channels

$$
 c_1-jb,\qquad j\in\{\pm1,\pm3,\pm5\},                 \tag{4}
$$

with twice its exponent, except that the guaranteed exponent at `2` is one less.
The number of channels is six regardless of the number or size of the prime
divisors of `a`.

This bounds the number of possible trace values per prime.  It does not yet give a contradiction: the product
on the right of (3) has degree six in quantities of size `O(a)`, while the
known compulsory divisor is only of size `a^2/2`.

## 2. A single global quintic factor

Put `S=delta^2-b^2`.  Since `S=a^2/theta`, the reciprocal of the polynomial
of `theta` gives

$$
 q(S)=S^5-15a^2S^4+42a^4S^3-30a^6S^2+5a^8S-{a^{10}\over11}=0. \tag{5}
$$

The constant term is integral because `11 | a`.  Hence

$$
 E(T)=q(T^2-b^2)=-f(T)f(-T).                            \tag{6}
$$

Writing the odd and even parts of `f` as

$$
 O(T)=T^5+c_2T^3+c_4T,\qquad
 V(T)=c_1T^4+c_3T^2+c_5,
$$

equation (6) is simply `E=O^2-V^2`.  It gives the exact coupled coefficient
system

$$
\begin{aligned}
 2c_2-c_1^2
   &=-5b^2-15a^2,\\
 c_2^2+2c_4-2c_1c_3
   &=10b^4+60a^2b^2+42a^4,\\
 2c_2c_4-c_3^2-2c_1c_5
   &=-10b^6-90a^2b^4-126a^4b^2-30a^6,\\
 c_4^2-2c_3c_5
   &=5b^8+60a^2b^6+126a^4b^4+60a^6b^2+5a^8,\\
 c_5^2
   &=b^{10}+15a^2b^8+42a^4b^6+30a^6b^4+5a^8b^2+{a^{10}\over11}.
                                                               \tag{7}
\end{aligned}
$$

Thus the local signs are not six independent variables.  They must all be
shadows of one integer quintic `f`.  This is the concrete transfer of the
"one coupling" idea: the coefficients of one norm polynomial retain the
joint information from all five embeddings.

## 3. Proof of the six-channel theorem away from 2 and 11

Let `ell != 2,11` be a prime and let `e=v_ell(a)>0`.  The extension `K/Q`
is unramified at `ell`.  At every prime ideal `q | ell`, equation (1) gives

$$
 v_q((\delta-b)(\delta+b))=2e.
$$

Because `ell` does not divide `2b`, at most one of `delta-b` and `delta+b`
is divisible by `q`.  Therefore exactly one is divisible by `q^(2e)`.  Fix
one `q | ell`.  Among the five conjugates of `delta`, suppose precisely `k`
are congruent to `+b` at `q` and the remaining `5-k` to `-b`.  Then

$$
 f(T)\equiv(T-b)^k(T+b)^{5-k}\pmod{q^{2e}}.             \tag{8}
$$

The coefficient of `T^4` on the right is `(5-2k)b`.  Since `c_1` is a
rational integer and `ell` is unramified,

$$
 \ell^{2e}\mid c_1-(5-2k)b.                             \tag{9}
$$

As `k=0,...,5`, the possible multipliers are exactly
`5,3,1,-1,-3,-5`.  Thus `ell^(2e)` divides one of the six factors in (4).

If `ell` is inert, its prime ideal is Galois-invariant, so all five
conjugates have the same sign and only the channels `j=+/-5` occur.  If
`ell` splits completely, the Chinese remainder theorem realizes every
local sign pattern, hence all six values of `j` really are locally possible.
This is an exact counterexample to any attempt to replace the six channels
by fewer channels using local information alone.

## 4. The ramified prime 11 and the inert prime 2

Let `p` be the unique prime above `11`.  It is totally ramified with
`v_p(11)=5` and `v_p(theta)=1`.  If `e=v_11(a)`, then

$$
 v_p(a^2/\theta)=10e-1.
$$

Because `2b` is a `p`-unit, `delta` is congruent to one sign of `b` modulo
`p^(10e-1)`.  The prime is Galois-invariant, so all five conjugates have the
same sign.  Hence `c_1-5b` or `c_1+5b` has `p`-valuation at least `10e-1`.
For a rational integer, its `p`-valuation is five times its 11-adic
valuation.  Therefore

$$
 v_{11}(c_1\mp5b)\ge \left\lceil{10e-1\over5}\right\rceil=2e. \tag{10}
$$

At the unique inert prime above `2`, if `e=v_2(a)`, CQ13 proved that the two
factor valuations are `1` and `2e-1`.  Choosing the factor with the higher
valuation and again using Galois invariance gives

$$
 2^{2e-1}\mid c_1-5b\quad\hbox{or}\quad 2^{2e-1}\mid c_1+5b. \tag{11}
$$

Multiplying the contributions (9)--(11) over all rational primes dividing
`a` proves (3).

## 5. Capacity sharing and what has actually been controlled

For any prime `ell>5` dividing `a`, the six channels are mutually exclusive:
if `ell` divided two different factors `c_1-jb` and `c_1-j'b`, then it would
divide `(j-j')b`; but `gcd(a,b)=1` and every nonzero difference among the
six multipliers has prime factors only `2,3,5`.  Thus each large prime power
of `a^2` is spent in exactly one trace channel.  Two channels cannot silently
spend the same large prime's exponent capacity.

This argument applies to primes dividing the auxiliary integer $a$ in the eleventh cyclotomic equation. A uniform bound for the original divisor-sum network remains open.

## 6. Recursive obstruction and next proof obligation

The remaining obstruction is now sharply stated.  A local split prime can
choose any of six bins, so (3) alone is compatible with arbitrary Chinese
remainder allocations.  A contradiction must use the fact that the same
`c_1` occurs in all six factors and simultaneously extends to integers
`c_2,...,c_5` satisfying all five equations (7), as well as

$$
 f(b)=-N(\delta-b),\qquad f(-b)=-N(\delta+b),            \tag{12}
$$

whose two values have the fixed squareclasses `(2,22)` from CQ13.

The next recursive step should therefore apply the same channel analysis to
the higher coefficients, not add more independent local sign variables.
For a given channel `j=5-2k`, equation (8) fixes **all** five coefficients
modulo the assigned prime power.  The desired next theorem is a joint-height
or resultant bound showing that the six corresponding coefficient vectors
cannot all be lifted by one integral quintic satisfying (7) and (12).

A useful target weaker than nonexistence is:

> Bound, independently of `omega(a)`, the product of the assigned prime
> powers that can be supported by any one integral solution of (7), after
> removing the forced `2,3,5,11` factors.

TR14 supplies the uniform six-channel skeleton for such a theorem.  It does
not supply the joint-height bound itself.

## 7. Verification and originality boundary

The accompanying checker verifies (5)--(7), the six coefficient patterns,
the exact `2`- and `11`-adic exponent arithmetic, the splitting behavior for
small primes, and finite regressions.  It does not verify the algebraic
number theory proof, replace Lean, or establish nonexistence.

No novelty claim is made.  The normalized square equation remains open in
the literature already recorded in CQ13.  This trace-channel formulation
was derived in this run and still requires specialist prior-art review.
