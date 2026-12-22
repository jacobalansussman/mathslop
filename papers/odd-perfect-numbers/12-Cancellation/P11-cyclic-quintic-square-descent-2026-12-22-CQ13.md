# Cyclic-quintic square descent for the normalized eleventh cyclotomic equation (CQ13)

Date: 2026-12-22  

Status: unconditional number-field reduction, conditional only on standard cyclotomic-field facts proved below; no nonexistence theorem yet

## 1. Result of this run

Continue from the GD12 equation

$$
 \Phi_{11}(t)=1+t+\cdots+t^{10}=11y^2,
 \qquad t>1\text{ odd}.
$$

GD12 proved that a solution must satisfy `t = 1 (mod 1320)`.  Put

$$
 a={t-1\over2},\qquad b={t+1\over2}.
$$

Then `gcd(a,b)=1`, `a` is divisible by `660`, and `b` is odd and prime to
`2*3*5*11`.

Let

$$
 h(X)=X^5-55X^4+330X^3-462X^2+165X-11
$$

and let `theta` be any root.  Equivalently,

$$
 \theta=\tan^2(\pi/11),\qquad
 K=\mathbb Q(\theta)=\mathbb Q(\zeta_{11}+\zeta_{11}^{-1}).
$$

The main new reduction is:

**Theorem (single-square cyclic-quintic descent).**  Every putative solution
produces an algebraic integer `delta in O_K` such that

$$
 \boxed{a^2+\theta b^2=\theta\delta^2.}                 \tag{1}
$$

There is no residual list of unit squareclasses in (1).  The reason is that
the ordinary and narrow class numbers of `K` are both one.

Define

$$
 X=N_{K/\mathbb Q}(\delta-b),\qquad
 Y=N_{K/\mathbb Q}(\delta+b).
$$

After replacing `delta` by `-delta` if necessary, `X,Y` are positive, and
for some positive integers `M,N` one has, in one of the two orientations,

$$
 \boxed{(X,Y)=(2M^2,22N^2)\quad\hbox{or}\quad(22M^2,2N^2),}
                                                               \tag{2}
$$

with

$$
 \boxed{MN={a^5\over22}.}                                  \tag{3}
$$

This is a second-level square allocation: the genus-two obstruction has been
converted into two coupled norm values with completely fixed squareclasses.
It does **not** yet prove that (1)--(3) have no solutions.

## 2. The cyclic quintic norm

Write

$$
 P(U)=U^5+55U^4+330U^3+462U^2+165U+11.
$$

The roots of `P` are `-tan^2(k*pi/11)`, `1 <= k <= 5`, so

$$
 P(U)=N_{K/\mathbb Q}(U+\theta).
$$

The reciprocal substitution in GD12 is exactly the identity

$$
 b^{10}P(a^2/b^2)=\Phi_{11}(t).                            \tag{4}
$$

Consequently a putative solution gives

$$
 N_{K/\mathbb Q}(a^2+\theta b^2)=11y^2.                  \tag{5}
$$

This makes the hidden arithmetic behind the genus-two quotient explicit.

## 3. Why the ideal is one prime times a square

The field `K/Q` is cyclic of degree five.  Its discriminant is `11^4`, while
the displayed generator `theta` has polynomial discriminant `2^40*11^4`.
The prime `11` is totally ramified.  If `p` denotes its unique prime ideal,
then

$$
 (\theta)=\mathfrak p,\qquad (11)=\mathfrak p^5.
$$

Put `F=a^2+theta*b^2`.  We claim

$$
 (F)=\mathfrak p\,\mathfrak a^2.                          \tag{6}
$$

At `p`, `b` is a unit, `v_p(theta)=1`, and
`v_p(a^2)>=10`, so `v_p(F)=1`.

The prime `2` is inert in `K`.  Since `a` is even, `b` is odd, and `theta`
is a 2-adic unit, `F` is a unit at the unique prime over `2`.

Now let `ell != 2,11`.  Because the Galois group has prime order five,
`ell` is either inert or splits completely.  In the split case, at most one
prime over `ell` can divide `F`: modulo a split prime this would require one
of the five distinct roots of `h` to equal the fixed residue
`-a^2/b^2`.  In the inert case there is only one prime.  Every residue degree
is therefore odd (`1` or `5`), and (5) forces the exponent of that prime in
`(F)` to be even.  This proves (6).

## 4. Class number one and removal of the unit twist

Let `r=2*cos(2*pi/11)`.  It has minimal polynomial

$$
 m(R)=R^5+R^4-4R^3-3R^2+3R+1,
$$

discriminant `11^4`, and

$$
 \theta={2-r\over2+r}.
$$

The Minkowski bound for the totally real quintic `K` is

$$
 {5!\over5^5}\sqrt{11^4}={14520\over3125}<5.
$$

Both `2` and `3` are inert: their images in
`(Z/11Z)^*/{+/-1}` are nonidentity elements of a group of order five.
Thus there is no integral ideal of norm `2`, `3`, or `4`.  Every ideal class
has an ideal below the Minkowski bound, so the class number is one.

For the narrow class number, `r` is a unit (its norm is `-1`).  Its five
Galois conjugates have sign vectors which are the cyclic conjugates of

$$
 (0,0,1,1,1)\in\mathbb F_2^5.
$$

These five vectors have rank five.  Hence the unit-signature map
`O_K^*/O_K^{*2} -> {+/-1}^5` is onto.  Both sides have order `2^5`, so its
kernel is trivial: every totally positive unit is a square.

Since the class number is one, (6) gives

$$
 F=\varepsilon\theta\gamma^2
$$

for a unit `epsilon`.  Every conjugate of `F`, `theta`, and `gamma^2` is
positive, so `epsilon` is totally positive and hence a square.  Absorbing
that square into `gamma` proves (1).

## 5. Fixed squareclasses after factoring `delta^2-b^2`

Equation (1) gives

$$
 (\delta-b)(\delta+b)={a^2\over\theta}.                  \tag{7}
$$

At the inert prime above `2`, let `e=v_2(a)>=2`.  In the residue field
`F_32`, the equation `delta^2=b^2` has the unique solution `delta=b` in
characteristic two.  Hence both factors in (7) are divisible by that prime.
Their difference is `2b`, of valuation one, and their valuations sum to
`2e`; they are therefore `1` and `2e-1`.  Taking norms gives odd exponents
`5` and `5(2e-1)` of the rational prime `2`.

At the prime over `11`, the right side of (7) has valuation
`10*v_11(a)-1`, which is odd.  Since `2b` is a unit there, exactly one of
the two factors carries this entire odd valuation.

At every other odd prime, each prime-ideal valuation on the right of (7) is
even; because `2b` is a unit at primes dividing `a`, exactly one factor gets
that even valuation.  Thus the rational norms `X,Y` have no nonsquare prime
factors except `2`, and exactly one also has `11`.  This proves (2).
Multiplying the two equations in (2) and using

$$
 XY=N(a^2/\theta)={a^{10}\over11}
$$

gives (3).

For a split rational prime `ell = +/-1 (mod 11)`, the five prime ideals over
`ell` can be assigned independently to `delta-b` or `delta+b` modulo `ell`;
the Chinese remainder theorem realizes all `2^5` sign patterns.  Therefore
the remaining contradiction cannot come from a local claim that a single
coupling forbids split-prime allocation.  It must use the global height or
the simultaneous algebraic relation (1), not merely the residue signs.

## 6. Transfer from the new ATG / coupling notes

The new `Fractional-Plunnecke` and `One-coupling` drafts show that one
entropy-maximizing coupling can make all partial sums submodular, giving a
bound uniform in the number of overlapping blocks.  Their applicable lesson
here is to retain one global witness rather than independent local square
choices.  In CQ13 that witness is `delta`; narrow class number one collapses
all unit twists into this single square.

There is no direct application of the additive-combinatorial inequality to
the multiplicative norm torus.  Moreover, complete splitting gives an exact
local counterexample to any claim that the one witness alone suppresses all
prime-by-prime sign patterns.  The surviving task is a genuinely global
rigidity statement for (1).

## 7. Precisely remaining breakthrough

It is now enough, for the `P=11` layer, to prove the independently meaningful
cyclic-quintic square-intersection statement

$$
 b^2+{a^2\over\theta}\notin K^{\times2}
 \quad\text{for coprime }a,b>0,
 \quad 660\mid a,\quad b=a+1,                            \tag{8}
$$

or equivalently to rule out (1)--(3).  Dropping `b=a+1` gives a cleaner but
strictly stronger conjecture and should not be assumed without testing.

The recursive next move is to study the two norm forms in (2) jointly,
especially the resultant of `N(delta-T)` at `T=+/-b`, while preserving the
single relation (1).  Separate congruence tests merely rediscover that `11`
is a square modulo `b` and do not close the argument.

## 8. Prior art and verification boundary

The normalized equation `(x^p-1)/(p(x-1))=y^2` is explicitly posed as open
on MathOverflow (2025), with only an `abc` finiteness argument for all
`p>3`.  Dupuy's 2007 class-number theorem treats
`Phi_p(x)=p*y^q` for **distinct odd primes** `p,q`; it does not cover the
square exponent `q=2`.  The present note makes no novelty claim for the
cyclotomic-field descent until a specialist literature comparison is done.

The companion checker verifies the polynomial transformations,
discriminants, splitting pattern for a regression set of primes, Minkowski
numerics, and the full rank of the unit-signature matrix.  The ideal-theoretic
argument remains subject to independent review. The general problem is open.
