# Size of the Euler component and separation of its integer weights

**Jacob Sussman** · AI-assisted proof draft for review · [Numerical checks](source/Grid-source/verify.mjs)

Let $N$ be odd with $\sigma(N)=2N$ and assume every ordinary exponent is 2 or 6. Write $E^\alpha$ for the component with odd exponent and $a_p=v_p(N)$. Use the [primitive positive weights](Weights.md) satisfying

$$
           \sum_{q\mid N}v_q(\sigma(p^{a_p}))w_q=a_pw_p .
$$

Put

$$
       U=\{p\mid N:\ p\ne E,\ p\equiv2\bmod3,\ p\not\equiv1\bmod7\}.
$$

**Theorem.** With no restriction on $\alpha$, the following bounds hold.

* At least 7,532 different primes in $U$ satisfy $p^{a_p}\mid\sigma(E^\alpha)$. At least 2,848 of them exceed one million.
* $E^\alpha>10^{128800}$ and $N>10^{257600}$.
* The weights at members of $U$ assume at least 2,093 distinct values.

In addition $w_E>1500\log E$ and $\min_{p\mid N}w_p>10360$.

The argument uses the unconditional ingredients of [the finite-zero estimate](Finite.md), hereafter [F], and the [height and weight comparison](Supply.md), hereafter [S]. No unverified zero hypothesis is used. The count includes all prime sizes, whereas the conditional count in [S] already starts above 12 billion.

## 1. Additional finite eliminations

By [the least-prime exclusion](Lengths37.md) every prime of $N$ exceeds 1000. For a square base, called type 3, $\Phi_3(p)=1+p+p^2$ divides $\sigma(N)$ and $p$ must be 2 modulo 3. For a sixth-power base, type 7, $\Phi_7(p)=1+p+\cdots+p^6$ divides $\sigma(N)$ and $p$ cannot be 1 modulo 7. Every output prime from type $j$ is 1 modulo $j$ by its order. Therefore every copy of a member of $U$ comes from the Euler row. We have $E\equiv1\bmod12$ and $E>2000$ since $(E+1)/2$ is odd and divides $N$.

The other two ordinary classes are $T_3$ (type 3, congruent to 1 modulo 7) and $T_7$ (type 7, congruent to 1 modulo 3). Set $X=10^6$ and $Y_0=90\,000\,000$. The [verifier](source/Grid-source/verify.mjs) starts with the five general passes of [F, Section 2], retaining all possible Euler assignments. It then imposes the exclusion of 2 and 4 modulo 7 for type 3 from $7\nmid\Phi_3(p)$, and makes the following further tests for inputs $p<X$.

1. When $q=\Phi_7(p)$ is certified prime, $q\equiv1\bmod21$. In fact $\Phi_7(p)\equiv1\bmod3$ for either possible residue of $p$. Such $q$ must be $E$. Exclude the type if $q$ is different from 1 modulo 4 or $q+1$ has an odd prime factor through 10,000 that is at most 1000 or already certified absent.
2. At each remaining type 7 input strip all prime factors of $\Phi_7(p)$ through $Y_0$. Use every prime $\ell\equiv1\bmod7$ up to this bound and the six progressions of order 7 modulo $\ell$. All divisors being stripped are in these progressions in the sense that $p$ has order 7 modulo the divisor. A remaining cofactor strictly between 1 and $Y_0^2$ is prime. For larger cofactors use the certificates below.
3. At type 3 divide out successive trial divisors $7,13,19,\ldots$ through the square root of the remaining cofactor. Every prime factor is 1 modulo 6, so any final cofactor larger than one is prime.

For any certified final cofactor $q>Y_0$ from type $j$, the only possibilities are the other ordinary type and the Euler assignment. At the ordinary type test the required residues and exclude any hit on a modulus through 10,000 already known absent or at most 1000. At the Euler assignment test $q\equiv1\bmod12$ and the same forbidden factors of $q+1$. Reject the input type only when both assignments fail. Repeat propagation through [F]'s five passes, then the cofactor checks and another five passes. A certificate or factorization that fails to resolve a cofactor makes no exclusion on account of that cofactor.

To certify a prime $q$ beyond the direct trial and sieve ranges, factor $q-1$. For $q=\Phi_7(p)$ use $q-1=p(p+1)(p^2+p+1)(p^2-p+1)$. For the other tests divide by small primes and recursively certify the remaining factor when possible. For each prime $r\mid q-1$ require a base $b$ between 2 and 32 with $b^{q-1}\equiv1\bmod q$ and $b^{(q-1)/r}\not\equiv1\bmod q$. The combined orders force $q-1\mid\varphi(q)$, proving primality.

The resulting upper numerators in units of $10^{-13}$ for primes below $10^8$ are 82,139,207,089 for $T_3$ and 444,096,980,900 for $T_7$. Together they give less than 0.052624.

## 2. Counting the primes

For $T_3$ and $T_7$ combined the range from $10^8$ to 12 billion contributes less than 0.02191 by [F, Section 2]. From there to $e^{76}$ use 0.31250 by [F, Section 4]. Above $e^{76}$ use 0.26556 from [F, Section 6] plus 0.00000002 for discarded inputs. Indeed in that proof at most $7z$ inputs are discarded at cutoff $z=\sqrt{x/1680}$, since every ordinary prime has capacity at most six. The reciprocal integral of this cost is at most $14e^{-38}/\sqrt{1680}$.

Write $\mu=\sum_{p\in U}1/p$. Summing the bound $1/p+1/(p(p-1))$ for each log abundancy, the second terms cost at most 0.001 and $1/E<0.0005$. Thus

$$
       \mu>0.69314-0.0015-0.052624-0.02191-0.31250
                  -0.26556-0.00000002>0.03904. \tag{1}
$$

Let $\mathcal P$ denote the surviving possible $U$ inputs below $X$. Put $b_p=1$ on a possible square input and $b_p=3$ on the others, including only primes with at least one possible assignment. Thus $a_p\ge2b_p$ for every actual prime in the list. The computation gives

$$
     |\mathcal P|=4684,\qquad
     |\{p\in\mathcal P:b_p=1\}|=1182,\qquad
     \sum_{p\in\mathcal P}1/p<0.036193 .
$$

Consequently more than 2,847 members of $U$ exceed $X$. To minimize the number of members needed to reach (1), all 4,684 smaller candidates can be used before any larger ones. Equivalently, charge $1/X$ for each member and add $\sum_{\mathcal P}(1/p-1/X)$. This proves the count of 7,532.

For the size bound set $C=12\,000\,000$. At $p>X$ we have $a_p\log_{10}p>C/p$. On the smaller list the verifier gives

$$
       \sum_{p\in\mathcal P}(C/p-2b_p\log_{10}p)_+ <339671.
$$

Since $E^\alpha>\sigma(E^\alpha)/2\ge\prod_{p\in U}p^{a_p}$,

$$
              \log_{10}(E^\alpha)>C\mu-339671>128809.
$$

Also $E^\alpha\mid\sigma(N/E^\alpha)<2N/E^\alpha$. This proves the claimed size bounds.

## 3. Separating the weights

Put $r=\log E/w_E$ and $\delta_p=w_p r-\log p\ge0$ by the weight maximum. Extend $b_p=1$ to members of $U$ above $X$. The Euler row identity as in [S, (14)] gives

$$
          \sum_{p\in U}b_p\delta_p<\tfrac12\log2<0.34658 .
$$

For a parameter $\eta$ bound the scores $(1/p-\eta b_p\delta_p)_+$. Their sum plus $0.34658\eta$ bounds $\mu$. In one group of equal weight let $q$ be its largest prime. Then $\delta_p\ge\log(q/p)\ge(q-p)/q$. Put $d=q-p$. A positive score requires $(\eta-1/p)d<1$. Since $p>1000$ and $d$ is a multiple of 6, we may use the cutoffs $D$ below.

| $\eta$ | $D$ | $G$ |
|---|---:|---:|
| 0.013 | 84 | 5.115 |
| 0.025 | 42 | 3.21 |

For $q>X$, the total positive score of the group is at most $G/q$. Indeed multiply by $q$ and bound each possible term by $(X/(X-D)-\eta d)_+$. All the primes are coprime to 5 and 11 and are neither 0 nor 1 modulo 7. Enumerating $q$ modulo 385 and summing over just the allowed $d=0,6,\ldots,D$ gives the table. These bounds also hold if one counts only the members above $X$.

For $\eta=0.013$ charge $c=5.115/X$ per group. The groups with $q>X$ have no positive excess over this charge. For smaller groups use the ordered candidate list $p_1<\cdots<p_n$ of Section 2. Put $F_0=0$ and

$$
 F_i=\max\left\{F_{i-1},
 \max_{\substack{k\le i\\p_i-p_k\le84}}
 \left(F_{k-1}-c+\sum_{j=k}^i
       (1/p_j-0.013 b_{p_j}(p_i-p_j)/p_i)_+\right)\right\}.
$$

This bounds the total excess on the first $i$ candidates. For any set of chosen group maxima, giving a prime to the smallest available maximum at least as large as itself only improves its score bound. So consecutive blocks suffice. Unused primes are allowed and a gap longer than 84 to the chosen maximum contributes zero. If a group has negative excess we may omit the group entirely in this upper bound.

The verifier gives $F_n<0.02383$. If there were at most 2,092 groups we would have

$$
         \mu<0.02383+2092c+0.013\cdot0.34658<0.03904 ,
$$

contradicting (1).

## 4. The scale of the integer weights

Take $\eta=0.025$. We will exclude $0<x=1/r\le1500$. For the primes exceeding $X$, Section 3 bounds the score by $3.21$ times the sum of $1/q$ over group maxima above $X$. At the maximum for weight $w$,

$$
           1/q\le e^{-wr}+\delta_q/X .
$$

Summing the geometric progression of all integer weights with $wr\ge\log X$ bounds that part of the score by

$$
            \frac{3.21}{X}\left(\frac1{1-e^{-r}}+0.34658\right)
                \le\frac{3.21}{X}(x+1.347).
$$

For a small prime $p\in\mathcal P$ the least possible integer weight is $\lceil x\log p\rceil$. Thus

$$
   \delta_p\ge\frac{\lceil x\log p\rceil-x\log p}{x}.
$$

The entire smaller list can be tested simultaneously as $x$ varies. Divide $[0,1500]$ into intervals $[i/M,(i+1)/M]$ with $M=128$. Let $S=2^{26}$, $R=MS$, $d_p=\lfloor S\log p\rfloor$ and

$$
      t_i(p)=R\max(1,\lceil i d_p/R\rceil)-i d_p.
$$

On this interval a lower bound for the numerator of the last fraction is $(t_i(p)-d_p-i-1)_+/R$. This uses the lower endpoint for the integer weight and the upper endpoint for the subtracted quantity. The 1 in the maximum uses positivity, including in the first interval. For the reciprocal of $x$ use $l_i/1500$ with $l_i=6$ for $i<32000$, 2 for $32000\le i<96000$, and 1 thereafter.

The verifier checks the following maximum using $K=40\cdot1500 R$.

$$
 \max_{0\le i<192000}\frac1K\sum_{p\in\mathcal P}
   \left(\left\lceil K/p\right\rceil-
       b_p l_i(t_i(p)-d_p-i-1)_+\right)_+ <0.022 .
$$

Consequently $\mu<0.022+3.21(1501.347)/X+0.025(0.34658)<0.03904$, a contradiction. Thus $w_E>1500\log E$. The maximum principle now gives $w_p\ge x\log p>1500\log1000>10360$ everywhere. $\square$

## 5. Numerical reproduction

Run the [verifier](source/Grid-source/verify.mjs) with Node.js. The code uses only built-in arithmetic. The finite-zero and large-sieve estimates from [F] above $10^8$ are inputs and have their own [checks](source/Finite-source/verify.mjs).

* The sieves store four bits per odd index as in [F]. They indicate composite numbers, exclusions of types 3 and 7, and certified absence as a prime divisor. Every new absence uses only already justified exclusions. The products with moduli up to $90\,000\,000$ stay below $2^{53}$. The order certificates and larger cofactors use BigInt.
* The logarithm calculation reduces the argument to $y\in[1,2)$ by powers of 2. For both $y$ and 2, use the first 30 terms of $2\sum_{j\ge0}z^{2j+1}/(2j+1)$ with $z=(y-1)/(y+1)$ at scale $10^{24}$. The lower sum rounds down. Adding 32 scale units per series covers the rounding and tail since $z\le1/3$. The verifier checks agreement of the two floors for $d_p$. The base-ten calculation uses the lower logarithm of the prime and upper logarithm of 10.
* For the residue enumeration and the finite list in Section 3 use scale $10^{13}$. Positive scores round up, penalties round down. The residue check returns upper bounds for $10^7 G$ before the final rounding to the displayed constants. In the last grid use $t_0=R$ and subtract $d_p$ successively, adding $R$ whenever a result is negative. This implements the ceiling formula exactly since $0<d_p<R$.
* Integer sums in the binary64 computations stay below $2^{53}$. Section 4 also checks that its largest accumulated integer score is safe. For integer divisions evaluated in binary64 before taking a ceiling or floor, the numerator is below $2^{53}$. Thus a nonintegral quotient, at distance at least the reciprocal of the divisor from an integer, cannot round across a boundary. Floating summaries after the comparison tests are for display.

The theorem is restricted to the specified exponents. It gives lower bounds on what a candidate must contain and does not rule out the family. This draft has not been peer reviewed or formally verified.
