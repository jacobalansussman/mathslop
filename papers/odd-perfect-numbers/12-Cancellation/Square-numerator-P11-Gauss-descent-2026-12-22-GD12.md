# Gauss descent for the normalized eleventh-cyclotomic square equation (GD12)

Date: 2026-12-22  

Status: unconditional exact reductions and congruence restrictions; the final genus-two rational-point problem remains open

## 1. Problem and result of this run

Consider

$$
 \Phi_{11}(t)=1+t+\cdots+t^{10}=11y^2,\qquad t>1.       \tag{1}
$$

For the odd-perfect-number application, `t` is odd.  This note proves:

**Proposition.** Every odd integer solution of (1) satisfies

$$
 \boxed{t\equiv1\pmod {1320}}.                              \tag{2}
$$

More importantly, every such solution gives coprime positive integers `R,S`
satisfying the exact simultaneous system

$$
\begin{aligned}
 S^2-11R^2&={t(t^3+1)\over2},\\
 RS&={(t-1)(2t^4+3t^3+t^2+3t+2)\over44}.             \tag{3}
\end{aligned}
$$

Thus the `P=11` square-numerator question is reduced to one oriented norm
equation plus one product equation.  Separate linear summaries would miss
the second equation; jointly they force (2).  This is not yet an exclusion of
`P=11`.

## 2. Gauss identity and the bounded common factor

Put

$$
 A=(t-1)(2t^4+3t^3+t^2+3t+2),\qquad V=t(t^3+1).
$$

Gauss's identity here is

$$
 4\Phi_{11}(t)=A^2+11V^2.                                  \tag{4}
$$

Equation (1) implies `t\equiv1 (mod 11)`: modulo 11,
`\Phi_{11}(t)=(t-1)^{10}`.  Hence `C=A/11` is integral, and (4) becomes

$$
 4y^2=11C^2+V^2.                                           \tag{5}
$$

There is an exact Bezout identity

$$
 -t\Phi_{11}(t)
 +(t^8+t^7+t^6+t^2+t+1)(t^3+1)=1.                         \tag{6}
$$

Therefore `gcd(y,V)=1`.  This is the key cancellation fact: no uncontrolled
product of shared primes remains.

## 3. The exact square allocation

Since `t` is odd, both `y` and
`H=2t^4+3t^3+t^2+3t+2` are odd.

First `t\equiv1 (mod 4)`.  If `t\equiv3 (mod 4)`, then `v_2(C)=1`, while
`4\mid V`.  Equation (5) is then `4\equiv12 (mod 16)`, impossible.

Now `4\mid C`, `V\equiv2 (mod 4)`, and

$$
 r={2y-V\over4},\qquad s={2y+V\over4}
$$

are positive integers.  Equation (5) and (6) give

$$
 rs=11(C/4)^2,\qquad \gcd(r,s)=1.                           \tag{7}
$$

Consequently exactly one of the coprime factors carries the prime 11:

$$
 (r,s)=(11R^2,S^2)\quad\hbox{or}\quad(R^2,11S^2).          \tag{8}
$$

Reduction modulo 3 chooses the orientation.  Equation (1) first forces
`t\equiv1 (mod 3)`.  Then `y\equiv\pm1`, `V\equiv2`, and the second orientation
in (8) would require either 2 to be a square modulo 3 or `1/11=2` to be a
square modulo 3.  Both are impossible.  Therefore

$$
 r=11R^2,\qquad s=S^2,
$$

which is exactly (3).  Notice that `gcd(R,S)=1`.

## 4. The new modulus 5 and modulus 8 restrictions

Modulo 5, write

$$
 c={(t-1)H\over44},\qquad v={t(t^3+1)\over2}.
$$

The joint system is `RS=c`, `S^2-11R^2=v`.  Exact enumeration of the five
residue classes gives

| `t mod 5` | `c mod 5` | `v mod 5` | number of `(R,S)` |
|---:|---:|---:|---:|
| 0 | 2 | 0 | 0 |
| 1 | 0 | 1 | 4 |
| 2 | 2 | 4 | 0 |
| 3 | 4 | 2 | 0 |
| 4 | 3 | 0 | 0 |

Thus `t\equiv1 (mod 5)`.

We already know `t\equiv1 (mod 4)`.  If `t\equiv5 (mod 8)`, then the first
equation of (3) becomes

$$
 S^2-3R^2\equiv7\pmod8,
$$

which is impossible because squares modulo 8 are `0,1,4`.  Hence
`t\equiv1 (mod 8)`.  Combining moduli `3,5,8,11` proves (2).

The restrictions do not automatically lift to powers: the companion checker
finds all classes `t\equiv1 (mod 3)` modulo `3^k` and all classes
`t\equiv1 (mod 5)` modulo `5^k` locally admissible for the reduced system in
the tested ranges.  No false infinite-descent claim is made.

## 5. Reciprocal symmetry and the genus-two endpoint

Set

$$
 z={t-1\over t+1},\qquad k={11\,2^5y\over(t+1)^5}.
$$

Then (1) gives the genus-four even model

$$
 k^2=11(z^{10}+55z^8+330z^6+462z^4+165z^2+11).             \tag{9}
$$

The two involution quotients are genus two.  With `u=z^2`, the first is

$$
 k^2=11(u^5+55u^4+330u^3+462u^2+165u+11).                 \tag{10}
$$

For `t>1`, `z\ne0`; using `u=1/z^2`, `v=k/z^5` gives the second:

$$
 v^2=121u^5+1815u^4+5082u^3+3630u^2+605u+11.             \tag{11}
$$

Every integer solution produces a rational point on (11) whose `u`-coordinate
is a nonzero rational square.  Determining those points is the remaining
arithmetic gap.  Unlike `P=7`, the reciprocal symmetry stops at genus two,
not an elliptic rank-zero quotient.

## 6. Relation to the global cancellation program and ATG

The new Balanced Contractions draft proves uniform Smith-valuation bounds
when hidden positions occur in independently transitive blocks.  Distinct OPN
prime powers do not currently supply those symmetries, so applying that theorem
directly would assume the missing global rigidity.

The useful transfer here is conceptual and exact: retain the two joint
invariants in (3) rather than projecting to separate square tests.  Bezout
identity (6) makes the two cancellation blocks coprime, and (7) says only the
single exceptional prime 11 can be allocated between them.  This realizes the
desired number-of-blocks-independent cancellation control for this one
cyclotomic layer, without claiming a general ATG theorem for OPN networks.

## 7. Scope

A density bound on a subset of primes alone does not control the Euler product over the remaining primes.

The nonsquareness of `sigma(p^v)` for positive even `v` and odd prime `p`, apart from `p=3,v=4`, follows from the classical square case of Ljunggren's
theorem.  The genuinely new target in this branch remains the *normalized*
equation `Phi_P(t)=P y^2`, not the unnormalized repunit-square equation.

## 8. Verification boundary

The checker verifies all polynomial identities, Bezout identity (6), parity
steps, the mod-3 orientation, the mod-5 table, the mod-8 obstruction, both
genus-two quotients, and a finite regression for `t<=500000`.  The finite
scan is not a proof.  No Mordell--Weil/Jacobian rank, Chabauty computation,
Lean verification, or novelty claim is made.
