# Euler-free cut duality in a hypothetical odd perfect number

21 December 2026 · for independent review

## Status

The cut identities in Sections 1–2 are elementary, unconditional consequences of odd perfection, subject to independent review. Section 3 is conditional on the still-open cubic denominator conjecture except in already certified restricted ranges. Section 4 is a finite exact experiment, not a proof. Section 5 records a correction to the preceding square-part three-step note. Nothing here proves that odd perfect numbers do not exist, and no novelty or formal-verification claim is made.

The point of the note is to replace a product over individually shared primes by one exact integer attached to an entire cut. It isolates a recursive expansion statement that a global simultaneous-cancellation proof would have to defeat.

## 1. Exact duality across every Euler-free cut

Assume that

$$
N=q^\alpha n^2
$$

is an odd perfect number in Euler form, where $q\equiv\alpha\equiv1\pmod4$. Write

$$
N=\prod_{p\in S}p^{a_p}.
$$

Let $U$ be a nonempty subset of $S\setminus\{q\}$, and put

$$
M_U=\prod_{p\in U}p^{a_p},\qquad L_U=N/M_U.
$$

Every exponent in $M_U$ is even, so $\sigma(M_U)$ is odd. Since $\sigma(M_U)\mid\sigma(N)=2N$, every prime factor of $\sigma(M_U)$ belongs to $S$, and its valuation does not exceed its capacity in $N$.

Define the internal, outgoing and incoming cut products by

$$
\begin{aligned}
A_U&=\prod_{r\in U}r^{\sum_{p\in U}v_r(\sigma(p^{a_p}))},\\
B_U&=\prod_{r\notin U}r^{\sum_{p\in U}v_r(\sigma(p^{a_p}))},\\
C_U&=\prod_{r\in U}r^{\sum_{p\notin U}v_r(\sigma(p^{a_p}))}.
\end{aligned}
$$

Exact valuation balance in $\sigma(N)=2N$ gives

$$
\boxed{\sigma(M_U)=A_UB_U,\qquad M_U=A_UC_U.}\tag{1}
$$

The supports of $B_U$ and $C_U$ lie on opposite sides of the cut, hence

$$
\gcd(B_U,C_U)=1.
$$

Therefore (1) is already the reduced abundancy fraction:

$$
\boxed{
\frac{\sigma(M_U)}{M_U}=\frac{B_U}{C_U},
\qquad D(M_U)=C_U.
}\tag{2}
$$

Here $D(m)=m/\gcd(m,\sigma(m))$. Thus the abundancy denominator of the whole block is not merely bounded by an incoming product: it **is exactly the total incoming cancellation across the cut, with multiplicity**.

For completeness, factor the complementary divisor sum as

$$
\sigma(L_U)=2A'_UC_U,\qquad L_U=A'_UB_U.
$$

Consequently

$$
\boxed{
\frac{\sigma(L_U)}{L_U}=\frac{2C_U}{B_U},
\qquad
\frac{\sigma(M_U)}{M_U}\frac{\sigma(L_U)}{L_U}=2.
}\tag{3}
$$

Because $M_U$ is a nontrivial proper divisor of $N$, it is deficient. Equations (2)–(3) give the sharp integer sandwich

$$
\boxed{C_U<B_U<2C_U.}\tag{4}
$$

No individual continuation path, injectivity assumption or bound on the number of participating primes occurs in (1)–(4). Mergers are counted correctly before anything is estimated.

## 2. The cut form of the cubic denominator problem

Put

$$
H(M)=\frac{M}{\operatorname{rad}(M)}.
$$

The proposed universal denominator inequality is

$$
H(m)\le 10^{16}D(m)^3
$$

for odd deficient $m$ with $4\nmid\sigma(m)$. It is still a conjecture in this generality. Applying it to an Euler-free block and using (2) would give

$$
\boxed{
\prod_{p\in U}p^{a_p-1}
\le 10^{16}C_U^3.
}\tag{5}
$$

Equivalently, with logarithmic squareful mass

$$
h(U)=\sum_{p\in U}(a_p-1)\log p
$$

and incoming cut height $\partial^-U=\log C_U$,

$$
\boxed{
h(U)\le16\log 10+3\,\partial^-U.
}\tag{6}
$$

This is a directed expansion inequality with a constant independent of both the number and sizes of the primes. It is exactly the kind of uniform statement the simultaneous-cancellation program needs. The already checked $P(m)\le1000$ denominator theorem makes (5) unconditional for blocks whose bases are all at most 1000; the general case remains open.

Taking $U=S\setminus\{q\}$ gives a particularly clean necessary condition. Since all odd factors of $\sigma(q^\alpha)$ lie in the regular part,

$$
C_U=\frac{\sigma(q^\alpha)}2.
$$

Thus the cubic conjecture would force

$$
\boxed{
\frac{n^2}{\operatorname{rad}(n)}
\le10^{16}\left(\frac{\sigma(q^\alpha)}2\right)^3.
}\tag{7}
$$

Equation (7) alone is not a contradiction. Its value is that it identifies the only boundary term: the Euler component. There is no leftover product of shared large primes.

## 3. The recursive breakthrough now has an exact shape

For a laminar family $\mathcal L$ of Euler-free prime blocks, summing (6) gives

$$
\sum_{U\in\mathcal L}h(U)
\le16|\mathcal L|\log10
+3\sum_{U\in\mathcal L}\partial^-U.\tag{8}
$$

An edge is counted on the right exactly once for every level of the recursive decomposition that it crosses. A proof of nonexistence along this route would therefore have the following shape:

1. recursively choose blocks with large accumulated squareful mass;
2. use cyclotomic order, reciprocal-reflection and higher-order compatibility to show that the same divisor-sum edges cannot cross too many selected levels;
3. derive the strict reverse of (8).

This is the useful ATG-style recursion here: apply the obstruction not to individual edges, but to the **cut obstruction created by the previous level**. The missing theorem can be stated without ATG language:

> **Laminar cancellation incompatibility.** Every hypothetical odd-perfect divisor-sum network admits a finite laminar family of Euler-free blocks for which the left side of (8) exceeds the right side.

That statement would imply nonexistence if the cubic cut inequality (6) is available for the selected blocks. A still stronger unconditional route would prove the reverse inequality directly from cyclotomic arithmetic and thus bypass the general denominator conjecture. Neither version is proved here.

This formulation also explains why ordinary strong connectivity is insufficient. Strong connectivity says every proper block has some leakage. It gives no lower bound on $C_U$. Equations (2) and (6) identify the required quantitative strengthening: incoming cut height must be at least one third of the block's squareful height, up to a fixed additive constant.

## 4. Exact checks and a near-extremal warning

The checker `verify_euler_free_cut_20261221.py` performs two independent exact tests.

First, the regular block in the classical Descartes spoof is

$$
M=(3\cdot7\cdot11\cdot13)^2.
$$

Direct factorization gives

$$
\gcd(M,\sigma(M))=3^2\cdot7\cdot13,
$$

and hence

$$
\frac{\sigma(M)}M=\frac{22021}{11011},
\qquad 22021=2\cdot11011-1.
$$

Treating 22021 as the formal special atom gives complementary ratio $22022/22021$, and the two ratios multiply to 2. This is only a spoof, not an odd perfect number, but it is an important warning: the inequality $B_U<2C_U$ can be nearly sharp. A proof based only on a fixed gap below 2 is unlikely to control the global problem. The denominator size is the useful datum.

Second, the checker enumerates every odd squarefree root $3\le r\le10^6$, retains the deficient blocks $r^2$, and compares $r$ with $D(r^2)^3$ by exact integer arithmetic. There are 402,244 deficient blocks. The largest observed ratio is

$$
\frac{r}{D(r^2)^3}=\frac{2379}{61^3}\approx0.0104811.
$$

All scanned blocks satisfy the much weaker project target $r\le10^{16}D(r^2)^3$. This is finite evidence only and overlaps earlier, larger finite denominator searches; it is included as a standalone check of the cut specialization, not as a novelty claim.

## 5. Correction to the preceding three-step sharpening

The unconditional theorem

$$
(Q_{S_2}^3)_{pp}\le\frac78
$$

from `Square-part-three-step-2026-12-21.md` remains sound. The stated conditional improvement from $7/8$ to $3/4$, however, was incomplete.

Forbidding only a two-full cyclotomic triangle does not exclude a split-return diamond. In matrix language a branch can have

$$
Q_{q,r_1}=Q_{q,r_2}=\frac12,
\qquad
Q_{r_1,p}=Q_{r_2,p}=1,
$$

while the final edge has weight $1/2$. Arithmetically, the corresponding obstruction has the shape

$$
p\mid F(q),\qquad
q\mid F(r_1),\ q\mid F(r_2),\qquad
r_1^2r_2^2\mid F(p),
\quad F(x)=x^2+x+1.
$$

It can realize the same full two-step return of a split branch without containing a two-full triangle. Therefore a correct sufficient criterion for the $3/4$ ceiling must exclude **both** two-full triangles and split-return diamonds. The earlier $7/8$ theorem is unaffected.

## 6. Open proof obligations

1. Prove (5) for the Euler-free blocks actually arising in an OPN, a potentially weaker target than the universal deficient-integer denominator conjecture.
2. Prove a laminar incompatibility theorem strong enough to reverse (8), with edge crossing counted by multiplicity and without a dimension-dependent loss.
3. Determine whether split-return diamonds can be excluded, or charged to higher-exponent vertices, by the same cut recursion.
4. Formalize only the unconditional cut identities first. Their Lean proof should require multiplicativity, valuation balance, parity of regular exponents and the proper-divisor deficiency inequality; it should not depend on the computational denominator certificate.

## Reproduction

Run with Python 3 and assertions enabled:

```sh
python3 -B verify_euler_free_cut_20261221.py --limit 1000000
```

The scan uses a smallest-prime-factor sieve and exact integer comparisons. No network access, probabilistic primality test or floating-point decision is used; decimals are display only.
