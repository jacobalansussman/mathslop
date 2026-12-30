# Finiteness at bounded weight ratio for lengths supported on 3 and 7

**Jacob Sussman** · AI-assisted proof draft for review · [Numerical checks](source/Powers-source/verify.mjs)

Let $N$ be odd with $\sigma(N)=2N$. Denote its smallest and largest prime divisors by $Y,P$ and its Euler prime by $E$. Write $a_p=v_p(N)$ and call $n_p=a_p+1$ the length at $p$. Ordinary primes are the prime divisors other than $E$. Use the primitive positive [weights](Weights.md)

$$
   \sum_{q\mid N} v_q(\sigma(p^{a_p}))w_q=a_pw_p,\qquad
   m=\min_p w_p,\quad W=\max_p w_p.
$$

**Theorem 1.** Suppose $Y>1000$ and all ordinary lengths have their prime factors in $\{3,7\}$. Then

$$
               \log P<7501\,W/m .
$$

Consequently the set under any fixed upper bound on $W/m$ is finite. There is no growth hypothesis on any exponent and no unverified zero hypothesis. The numerical inputs include the finite calculations of Platt and of Ramaré and Rumely used in [the finite-zero argument](Finite.md), hereafter [F].

The change from [F] is in the treatment of ordinary primes of very large exponent. On two specific sets their lengths have to contain a high power of 3 or 7. This makes many additional residues impossible. First estimate the size of these exceptional sets with an auxiliary sieve. Then use this estimate in the main sieve so that the exceptional primes can absorb arbitrarily many factors.

## 1. A more general reciprocal estimate

Throughout suppose $Y>1000$. Put $D=\{p\mid N:\ p\ne E,\ (n_p,21)=1\}$. At ordinary primes outside $D$ assign type 3 if $3\mid n_p$, type 7 otherwise. The factor $\Phi_j(p)=1+p+\cdots+p^{j-1}$ divides $\sigma(p^{a_p})$ at type $j$, so $p\not\equiv1\bmod j$. Its prime factors are 1 modulo $j$. Use the following sets of assigned primes of all sizes, as in [F, Section 1].

| Set | Type | Modulo 3 | Modulo 7 | Number of reduced classes modulo 42 |
|---|---|---:|---|---:|
| $T_3$ | 3 | 2 | 1 | 1 |
| $T_7$ | 7 | 1 | other than 1 | 5 |
| $U$ | 3 | 2 | 3, 5, 6 | 3 |
| $U$ | 7 | 2 | other than 1 | 5 |

At type 3, residues 2 and 4 modulo 7 would force $7\mid N$. In $T_3$ we have $7\nmid n_p$, and in $T_7$ we have $3\nmid n_p$. Thus for Theorem 1 the lengths in $T_j$ must be powers of $j$.

Put $b_3=14$, $b_7=8$ and define

$$
 \begin{aligned}
 H_j&=\{p\in T_j:\ a_p>10^{10},\quad j^{b_j}\mid n_p\},\\
 B&=D\ \cup\ \bigcup_{j=3,7}
       \{p\in T_j:\ a_p>10^{10},\quad j^{b_j}\nmid n_p\},\\
 \mu(S)&=\sum_{p\in S}1/p,\qquad \epsilon=\mu(B).
 \end{aligned}
$$

**Theorem 2.** Suppose all members of $D$ exceed $10^{37}$ and $\epsilon\le0.001$. Then $\mu(U)>0.0037$ and some member of $U$ lies below $e^{15000}$. When $\epsilon=0$ we have $\mu(U)>0.0063$ and some member lies below $e^{7500}$.

The bound on the location of $D$ is used for direct divisibility tests. No lower bound beyond 1000 is required on the location of $B\setminus D$. In particular the stronger statement applies when every ordinary length is divisible by 3 or 7 and only the lengths at $T_j$ above the exponent threshold are required to contain the indicated powers.

## 2. Direct eliminations

Write $X_0=10^8$, $X_1=12\,000\,000\,000$. Use the five passes of [F, Section 2] with the general lower cutoff 1000. Each pass allows either ordinary type or a possible Euler prime, including tests on the factors of $(E+1)/2$. Every such test is below the lower cutoff on $D$. None uses a growth condition on the exponents.

The [F] upper bound for $\mu((T_3\cup T_7)\cap[1,X_1])$ is 0.1035. We subtract the following additional exclusions of candidates counted in that bound. The last column sums $\lfloor10^{13}/p\rfloor$ over the excluded primes.

| Set | Range | Excluded | Lower numerator |
|---|---:|---:|---:|
| $T_7$ | $1000<p\le10^5$ | 260 | 166423880893 |
| $T_7$ | $10^5<p\le10^6$ | 1511 | 41338581962 |
| $T_3$ | $1000<p\le10^6$ | 538 | 32807716986 |

For $p\in T_7$ let $q=\Phi_7(p)$. If prime then $q\equiv1\bmod21$ and $q<10^{37}$. Neither ordinary type is possible, so $q$ would have to be $E$. Reject if $q\not\equiv1\bmod4$ or if $q+1$ has an odd prime factor at most 1000. To certify primality use

$$
      q-1=p(p+1)(p^2+p+1)(p^2-p+1).
$$

Factor the right side by trial division. For each prime factor $r$ require a base $2\le b\le32$ with $b^{q-1}\equiv1\bmod q$ and $b^{(q-1)/r}\not\equiv1\bmod q$. Then the orders together force $q-1\mid\varphi(q)$, proving primality. A failed certificate makes no exclusion.

For $p\in T_3$ divide $\Phi_3(p)$ repeatedly by successive integers $7,13,19,\ldots$ through the square root of the remaining cofactor. Every prime factor is 1 modulo 6, so the final cofactor is 1 or prime. If it is a prime $q>90\,000\,000$, test its two possibilities. The Euler test is as above. As an ordinary prime it must be of type 7, so $q\not\equiv1\bmod7$ and $q$ cannot have order 7 modulo any prime at most 1000. Reject only if both possibilities fail.

These exclusions save more than 0.02405. For $X_1\le p\le e^{76}$ use [F, Sections 3 and 4] unchanged. All order exclusions there use moduli below 1000. Thus

$$
          \mu((T_3\cup T_7)\cap[1,e^{76}])
             <0.1035-0.02405+0.31250. \tag{1}
$$

## 3. Additional order restrictions at the large exponents

If $p\in H_j$ and $\ell\le10^7$ is a prime certified absent in the five passes, $p$ cannot be a nonidentity member of the subgroup of order $j^{v_j(\ell-1)}$ modulo $\ell$. Indeed that order divides $j^{b_j}$ and hence $n_p$. The prohibited residues would give $\ell\mid\sigma(p^{a_p})$. Use only $\ell>7$.

The following upper numerators for $\mu$ use units of $10^{-13}$. We deliberately allow overlap. Write $Z=\lfloor e^{16}\rfloor=8886110$.

| Range | $H_3$ | $H_7$ |
|---|---:|---:|
| $1000<p<10^7$ | 1942181 | 20409762250 |
| $Z<p<X_1$ | 77792379 | |
| $Z<p<X_0$ | | 26584204254 |
| $X_0\le p<X_1$ | | 184214952205 |

For the first line impose the extra order exclusions for all the indicated absent primes through $10^7$. For the next two lines use a segmented sieve with primes through 150000, excluding zero for primality and the additional order classes at certified absent primes. The last line is the ordinary $T_7$ bound in [F]. Thus

$$
 \mu(H_3\cap[1,X_1])<0.00001,\qquad
 \mu(H_7\cap[1,X_1])<0.025. \tag{2}
$$

## 4. Two integer sieves

For primes $\ell$ coprime to 42 let $\nu(\ell)$ be the number of forbidden classes, including zero. In each application use $f(\ell)=\nu(\ell)/(\ell-\nu(\ell))$, extending multiplicatively on squarefree indices over these primes, and write

$$
 F(u)=\sum_{k\le e^u}f(k),\quad I(u)=\int_0^u F(v)\,dv,\quad
 M(u)=\sum_{\ell\le e^u}\nu(\ell)\log\ell/\ell.
$$

Use $f(1)=1$. As in [F, Sections 5 and 6], on one progression modulo 42 in $[X,x]$ the number avoiding the forbidden classes through $z$ is at most

$$
          1+\frac{(x-X)/42+z^2}{F(\log z)}. \tag{3}
$$

This is the [large sieve of Fletcher, Nielsen and Ochem, Proposition 1](https://mathdept.byu.edu/~pace/OPNSieves_web.pdf) with interval rounding. The denominator satisfies

$$
 uF(u)\ \ge\ I(u)+\int_0^u F(u-v)\,dM(v). \tag{4}
$$

Expand $\log k$ over its prime factors in $uF(u)-I(u)$. Excluding one prime $\ell$ from a sum for $F$ leaves at least $F/(1+f(\ell))$ at the same argument, proving (4). A lower cumulative bound for $M$ with nonnegative increments may replace it in (4) by partial summation.

We use three choices of $\nu$.

* For the **auxiliary** denominator $F_j^H$ use $\nu(\ell)=j^{v_j(\ell-1)}$ at certified absent primes $\ell\le Z$, and 1 elsewhere. This applies to $H_j$ after removing inputs at most $z$.
* For the **full** denominator $F_j$ take $\nu(\ell)=1+(j-1)[\ell\equiv1\bmod j]$, the denominator of [F]. This represents excluding zero and the residues of order $j$.
* For the **modified** denominator $\widetilde F_j$ change the full choice to 1 at members of $H_{10-j}$ above $X_1$. These primes retain the exclusion of zero. Additional changes for smaller members, $E$ and $B$ are accounted for separately below.

For $v\ge16$ the contribution to $M(v)$ from primes above $e^{16}$ is at least $0.999(v-16)-0.025$ for the auxiliary choice and $1.996(v-16)-0.025$ for the full choice. These follow from [F, (7)] and the same argument at modulus 1 alone. In the latter calculation the main coefficient is 1, the relative error beyond $10^{10}$ is at most 0.000213 and the square-root errors through $10^{10}$ fit in the same 0.025 allowance. See [Ramaré and Rumely, Theorems 1, 2 and Table 1](https://ramare-olivier.github.io/Maths/rumely.pdf).

## 5. Bounding the primes at which order exclusions are removed

Let $c_3=1$, $c_7=5$ be the numbers of classes for $T_j$. Put $A_j(r)=\#\{p\in H_j:X_1<p\le e^r\}$. On $( (i-1)/16,i/16]$ for $369\le i\le6400$, apply (3) with $x=e^r$, $z=\sqrt{x/420}$. Removing inputs at most $z$ and allowing interval rounding costs at most $z+c_j$ in total. Since $\log X_1>23$ and $\log420<97/16$, this gives

$$
 e^{-r}A_j(r)\le d_{j,i}
    =\frac{11c_j}{420 F_j^H(\lfloor(i-98)/2\rfloor/16)}+10^{-6}.
$$

Indeed $z/x+5/x<10^{-6}$ for $r\ge23$. We use computed lower bounds for the denominators throughout. At $v=i/16$ partial summation now bounds the reciprocal and log-weighted reciprocal sums over $H_j$ in $(X_1,e^v]$ by

$$
  D_{j,i}=d_{j,i}+\sum_{k=369}^i\frac{d_{j,k}}{16},\qquad
  L_{j,i}=\frac{i}{16}d_{j,i}
                  +\sum_{k=369}^i\frac{k-16}{256}d_{j,k},
$$

respectively. The second uses $r-1\le(k-16)/16$ in the integral. Set both bounds to zero through $i=368$.

The cumulative measure from primes above $e^{16}$ for the modified denominator is at least

$$
        1.996(i/16-16)-0.025-(j-1)L_{10-j,i} \tag{5}
$$

at grid point $i/16$, $i>256$. This subtracts exactly the required bound for the omitted order classes. The auxiliary calculation uses no information from the modified denominator.

For both calculations take the nonnegative running maximum of the corresponding lower bounds for the large-prime measure. Place every increment at the **next** grid point. The resulting measure is dominated cumulatively by the true measure at every real argument. For small primes place each contribution at the grid point rounded up, with its mass rounded down. Compute the initial squarefree sums through $Z$ directly. At $u=i/16>16$ apply (4) with a left sum of width $1/16$ for $I$, and use the previously computed lower bounds for $F((i-k)/16)$ for increments at $k/16$. This gives lower bounds by induction.

The auxiliary calculation goes to $u=200$, the modified one to 400. At the endpoint $i=6400$ the first calculation gives

| Type | $D_{j,6400}$ upper bound | $L_{j,6400}$ upper bound |
|---|---:|---:|
| 3 | 0.013390 | 0.511 |
| 7 | 0.304488 | 15.296 |

The modified sieve uses the bounds at each intermediate grid point, including the terminal contribution in the partial summation formula.

## 6. Integrating the modified sieve

For $X=e^T$, $T\ge76$ and $x\ge X$ put $z=\sqrt{x/1680}$ and $u=\log z$. Count primes of each assigned type in $[X,x]$. Discard inputs at most $z$. Also discard any input $p$ for which the mandatory $\Phi_j(p)$ hits an ordinary prime $\ell\le z$ with $a_\ell\le10^{10}$. Across disjoint classes at most $(1+10^{10})z$ inputs were discarded since each hit consumes a copy of $\ell$ in $\sigma(N)=2N$. Integrating this cost against $dx/x^2$ from $X$ to infinity, including the rounding terms of (3) for up to eight classes, gives

$$
              \frac{2(1+10^{10})}{\sqrt{1680X}}+\frac8X<2\cdot10^{-8}. \tag{6}
$$

Any remaining hit on an order-$j$ residue must be at $E$, at a member of $B$ or at a member of $H_{10-j}$. Indeed the target is 1 modulo $j$ and every assigned prime in this class has the opposite type. For the modified sieve we must still remove the order restrictions for $B$ and for $H_{10-j}$ below $X_1$. For the full sieve remove them for $B$ and all of $H_{10-j}$.

Reducing $\nu(\ell)$ from $j$ to 1 costs a factor at most $(\ell-1)/(\ell-j)$ in the reciprocal denominator. To see this, write each denominator as $A+f(\ell)A'$ with $0\le A'\le A$, then maximize the ratio at $A'=A$. For a collection of such primes above 1000 of reciprocal sum $h$, their joint cost is at most $\exp(k_j h)$ with $k_3=2.016$, $k_7=6.048$, using $\log(1+x)\le x$. Omitting $E>2000$ entirely costs at most 1.004 as in [F].

First set $T=76$. Integrating the nonconstant part of (3) for the modified choice through $u=400$ before the extra factors just described gives

$$
 V_j=\frac{2c_j}{42}\int_{u_*}^{400}
      \frac{1.025-e^{-2(u-u_*)}}{\widetilde F_j(u)}\,du,\qquad
         u_*=(76-\log1680)/2>34.25.
$$

The grid calculation yields $V_3<0.044192$, $V_7<0.20960$. It lowers $u_*$ to 34.25 both in the exponent and in the lower limit, increasing the integral. On each grid cell use the left denominator and right numerator. At the right endpoint put $x'=2((i+1)/16-34.25)$. Bound the subtracted exponential from below by $(1-x'/65536)^{65536}$, rounding down by repeated squaring.

For the rest of the integral we return to the full denominator. Define $(\beta_3,C_3)=(5.29,16.36)$, $(\beta_7,C_7)=(5.57,18.51)$. By [F, (6)] and the integration in [F, Section 6], the contribution above $u\ge u_0\ge196$ including the Euler factor but before the other extra factors is at most

$$
 Q_j(u_0)=1.004\frac{4c_j C_j}{42}
    \frac{1.025}{0.996(u_0+\beta_j)}
    \left(\frac{u_0+\beta_j}{60+\beta_j}\right)^{0.004}.
$$

Here the subtracted exponential can simply be dropped. Useful upper bounds are

| $u_0$ | $Q_3$ | $Q_7$ |
|---|---:|---:|
| 196 | 0.008034 | 0.045385 |
| 400 | 0.004002 | 0.022620 |

## 7. Closing the estimates

Write $h_j=\mu(H_j)$. Combine (2) with $D_{j,6400}$ for the range through $e^{400}$. For the remaining range start at $T=400$ so that the starting $\log z$ exceeds 196. Use the full sieve including the exceptional factors and (6). We get

$$
 \begin{aligned}
 h_3&<0.01341+0.008034 e^{2.016(h_7+\epsilon)},\\
 h_7&<0.32950+0.045385 e^{6.048(h_3+\epsilon)}.
 \end{aligned}
$$

Both $h_j<0.694$ because $\log(1+1/p)\ge0.999/p$ above 1000 and the total log abundancy is $\log2$. Use $\epsilon\le0.001$ in the first inequality to give $h_3<0.0461$. The second gives $h_7<0.391$, and the first then gives $h_3<0.032$.

Thus the total reciprocal sum over $T_3,T_7$ above $e^{76}$ is below

$$
 \begin{aligned}
 &1.004\left(0.044192e^{2.016(0.025+\epsilon)}
                +0.20960e^{6.048(0.00001+\epsilon)}\right)\\
 &\qquad+0.004002e^{2.016(0.391+\epsilon)}
        +0.022620e^{6.048(0.032+\epsilon)}+0.0000001.
 \end{aligned} \tag{7}
$$

The first line uses the modified sieve up to $\log z=400$ with (2). The second uses the full sieve from there on and includes the rounding and discard costs. The bound is below 0.29493 for $\epsilon\le0.001$ and below 0.29337 for $\epsilon=0$.

Each prime contributes less than $1/p+1/(p(p-1))$ to log abundancy. Summing the remainders costs at most 0.001, and $1/E<0.0005$. By (1) and (7),

$$
 \mu(U)>0.69314-0.0015-\epsilon
       -(0.1035-0.02405+0.31250)
       -\begin{cases}0.29337&\epsilon=0,\\0.29493&0<\epsilon\le0.001.\end{cases}
$$

This proves both reciprocal bounds. To localize them, use the full sieve on three type 3 classes and five type 7 classes in $U$. For $T=7500$ or $15000$ set $u_0=T/2-4$. The sum above $e^T$ is below

$$
       3 Q_3(u_0)e^{2.016\cdot0.392}
         +Q_7(u_0)e^{6.048\cdot0.033}+2\cdot10^{-8},
$$

since the starting $\log z$ exceeds $u_0$. This is less than 0.00590 or 0.00296 respectively, proving Theorem 2. $\square$

## 8. From the reciprocal estimate to finiteness

In Theorem 1 we have $D=B=\varnothing$. Indeed an ordinary length in $T_j$ must be a power of $j$, and a power exceeding $10^{10}$ is divisible by $j^{b_j}$. Choose $p\in U$ below $e^{7500}$. No ordinary divisor sum can supply $p$. A nontrivial order dividing an ordinary length would force $p$ to be 1 modulo 3 or 7. Order one requires $p$ to divide that length, impossible since $Y>1000$.

Put $r=\log E/w_E$. By the [weight maximum principle](Weights.md), $w_q r-\log q$ is nonnegative on the support. The sum of these differences over the odd prime factors of $\sigma(E^{a_E})$, with multiplicity, is $\log2-\log(\sigma(E^{a_E})/E^{a_E})<\log2$. The prime $p$ occurs at least twice there. Therefore

$$
        mr\le w_p r<\log p+\tfrac12\log2<7501,
        \qquad \log P\le Wr<7501\,W/m .
$$

Bounded $P$ implies finiteness by the [primitive divisor theorem](https://mathworld.wolfram.com/ZsigmondyTheorem.html). Every length at least three forces a prime divisor of $N$ with that order, so the length is smaller than $P$. This finishes Theorem 1. $\square$

## 9. Reproduction and limits

Run the [verifier](source/Powers-source/verify.mjs) with Node.js. It checks the extra eliminations, the tables of the two new sieves and the final numerical comparisons. The underlying five-pass rules, baseline upper sums, middle integral and full denominator bound are from [F] and its [verifier](source/Finite-source/verify.mjs).

* The table of odd numbers below $10^8$ records composite, type 3 excluded, type 7 excluded and certified absent in bits 0 to 3. The large-power exclusions in Section 3 are added only after Section 2 and the two denominator computations. They never add a certified absence. To generate a subgroup of size $s=j^a$ modulo $\ell$, try bases raised to $(\ell-1)/s$ until the result has nontrivial $(s/j)$th power, then use all its nonidentity powers.
* The segmented computation uses blocks of $2^{22}$ indices in $42k+29$ and $6k+1$ respectively, skipping $7\mid k$ in the latter. The modular products in these sieves and the five passes are below $2^{53}$. Larger powers for the primality certificates use BigInt. Reciprocal sums are rounded up for upper bounds and down for savings. In computing $\lfloor10^{13}/p\rfloor$, a nonzero distance to an integer is at least $1/p$, greater than the possible division error.
* As in [F], bracket $\exp(1/4096)$ at scale $10^{26}$ by the first eleven terms starting at degree zero with each successive term rounded down, and the same sum plus 20 units. Iterate with directed rounding and check agreement of the integer floors through log 16. Use the lower logarithm in prime contributions and the upper mesh point to place a jump. The prime terms, squarefree sums and denominator bounds are rounded down at scale $10^{12}$. All sieves here have $\nu(\ell)\le\ell/2$, checked on the small primes. Thus the individual squarefree terms stay at most one. Use integer division for large multipliers. For multipliers at most 1000 the scaled numerators are at most $10^{15}<2^{53}$, so division cannot round across a floor boundary. The code checks the cumulative sums in this stage are safe integers.
* The subsequent recurrences use BigInt, with upper rounding for losses and integrals that bound reciprocal sums. The final checks compare the fractional power in $Q_j$ by raising to the 250th power. For positive exponentials with argument at most 2, use 30 terms after the constant rounded up, then add the last term again to cover the remaining tail.

These results do not exclude unbounded weight ratios or all possible sets of lengths. The argument is a research draft and has not been peer reviewed or formally verified.
