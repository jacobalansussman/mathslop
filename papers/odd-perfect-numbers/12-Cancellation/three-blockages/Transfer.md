# Four size cuts in the three-tier model

[Overview](README.md) · [Original sieve](../two-obstructions/Sieve.md) · [Checks](check.py)

## Result

Keep exactly the three envelopes in the original sieve. Write $L=\log P$ and let $P$ grow. Each regular prime $p$ has prime length $m=\ell_p=a_p+1$. The Euler prime $Q$ and its exponent are unrestricted. Put $W(p)=p\ell_p$.

| Tier | Length | Base bound |
|---|---|---|
| 1 | $[P^2/2,P^2]$ | $P^8$ |
| 2 | $[P^{1.1},P^{1.9}]$ | $P^{10}L/m$ |
| 3 | $[P/2,P]$ | $2P^9L^2$ |

Set $S_p=\Phi_m(p)$, $S_Q=\sigma(Q^\alpha)$, $F(U)=\sum_{q\in U}(\ell_q-1)\log q$ on regular bases, $F$ its total, $F_1$ its tier 1 part and $R=\sum_{p\ne Q}\log(S_p/\operatorname{rad}S_p)$ over regular rows. All incidences below are **actual** distinct arrows $p\to q$ between regular primes, meaning $q\mid S_p$. Each costs $\log q$, once. Let $B(q,m)$ denote the largest absolute nontrivial additive Fourier coefficient of the subgroup of order $m$ in $\mathbb F_q^\times$, with the sum unnormalized.

Fix $0<\eta<1/20$. Charge an arrow with $q>P^7$ to a quantity $D$ if it meets any line of the table, counting overlaps once. Here $n=\ell_q$. Constants $C,D_0$ below are sufficiently large fixed numbers in that order.

| Source → target | When charged |
|---|---|
| 2 → 1 | $q>D_0P^8/L$, $W(p)>CP^{10}$, $p-1$ has a prime factor in $[P/2,P]$, and $B(q,m)>P^{1-\eta}$ |
| 1 → 2 | $W(q)>CP^{10}$, $q-1$ has no prime factor in $[P/2,P]$, and $B(q,m)> nP^{-\eta}$ |
| 2 → 2 or 3 | $W(q)>P^{10}/L^2$ and $B(q,m)>nP^{-\eta}$ |

**Theorem 1.** With no exponential-sum hypothesis,
$$
 F\ll_\eta P^{10}/L+R+D. \tag{1}
$$
Using the rational abc inequality for every fixed positive increment gives
$$
 \boxed{F\ll_\eta P^{10}/L+D.} \tag{2}
$$

Thus the test can be made on exceptional **payments**. A bad frequency at one unused length costs zero. There is no test on a tier 1 source feeding tier 3.

**Corollary.** Suppose $B(q,m)\ll m^\theta$ in the tested ranges for some fixed $\theta<10/19$. With rational abc, $F\ll P^{10}/L$. In particular $F_1\gg P^{10}$ is impossible for large $P$, with no additional small-repeat or total-size assumption. Choose $\eta$ strictly smaller than $1-1.9\theta$ and $1.1-2\theta$ as well as $1/20$. The earlier $0.52$ works. Without abc the same conclusion holds for $R=o(F)$, including squarefree regular rows.

The tests on middle-to-bottom arrows and some middle targets are additional ranges compared with the original note. This trade removes its mass assumptions. The pointwise estimate remains unproved. The endpoint $10/19$ is excluded.

## 1. Counting tools and exceptional copies

At $q>P^7$ a contributing regular base has order $m$ modulo $q$. The exceptional length prime is too small. There are boundedly many possible $m$ since their product divides $q-1$ and $q\le P^{10}$. We use the elementary [progression sieve, §2](../two-obstructions/Sieve.md), with $z=P^\kappa$, $0<\kappa<\eta/10$. For a fixed length, primes $p\le Y\le P^{11}$ in the subgroup, also $p\equiv1\pmod b$ for $b=1$ or a tier 3 length, number at most
$$
 O_\eta\left(\frac{Ym}{bqL}+P^{4\kappa}B(q,m)L+z\right). \tag{3}
$$
In brief, each progression of multiples of a squarefree sieve modulus up to $z^2$ has discrepancy $O(B\log q)$ by Fourier completion. The squared Selberg weights in that proof cost at most $O(z^4)$ on the errors and save $\gg\log z$ on the main term. Without a subgroup, the corresponding bound is $O_\eta(Y/(bL)+z^4+z)$ for any prime $b>z$.

Whenever $B\le nP^{-\eta}$ the error in (3) is $o(n)$. We will also apply this conclusion for tier 3 **sources**, without testing their coefficients. Indeed [Bourgain–Glibichuk–Konyagin, Theorem 1.1 in Kowalski's exposition](https://people.math.ethz.ch/~kowalski/small-subgroups.pdf) gives $B\ll m q^{-\nu}$ for some fixed $\nu>0$ since $m\ge q^{1/11}$ for large $P$. Here $m\le P\le 2n$. Decrease $\kappa$ further so $4\kappa<7\nu$. The same argument gives $o(n)$ on any remaining pair with $m\le 2n$.

All repeat payments and Euler output together cost at most
$$
 T=R+\log S_Q\le 2R+O(P^9L^3). \tag{4}
$$
For clarity, $\alpha\log Q$ is the mass into $Q$. Repeats cost at most $R$. For $Q\le P^{20}$ there are $O(P^9L^2)$ possible first suppliers. For larger $Q$, one supplying row gives $\log Q=O(P^2L)$, there are $O(P^2)$ possible prime lengths dividing $Q-1$, and at most $P^2$ distinct roots per length since every base is below $Q$. Finally $S_Q\le2Q^\alpha$. Also the output from any regular set $U$ has log mass at most $F(U)+\log 2$ by multiplicativity and perfection.

## 2. Bounding the first tier

A tier 2 target $q$ with $W(q)>CP^{10}$ and no tier 3 length dividing $q-1$ receives no tier 3 arrow. For uncharged arrows from the other two tiers take $Y=P^{10}L/m$ in (3), $b=1$. Their total count is
$$
 O_\eta(P^{10}/q)+o(n).
$$
Choose $C$ so this is at most $(n-1)/2$. Thus the full set $U$ of these targets satisfies $F(U)\le2(T+D)$.

Omit tier 1 targets up to $D_0P^8/L$ and those with a prime divisor of $q-1$ in either outer length band. There are $O(P^8/L^2)$ such primes by the ordinary prime upper bound and the no-subgroup version of (3), since the reciprocal sum over either dyadic prime band is $O(1/L)$. They cost $O(P^{10}/L)$.

The other tier 1 targets receive only middle-tier regular inputs. For $W(p)\le CP^{10}$ use (3) with $Y=CP^{10}/m$ and $b=1$. Here even $B\le m\le P^{1.9}$ suffices for an $o(P^2)$ error. For larger suppliers outside $U$, some tier 3 length $b$ divides $p-1$. Apply (3) to uncharged lengths with $Y=P^{10}L/m$, summing over $O(P/L)$ primes $b$ of reciprocal sum $O(1/L)$. For these suppliers whether an incidence is charged depends only on $q,m$ once the size and inherited congruence conditions hold. The total count of both groups, apart from charges, is
$$
 O_{C,\eta}(P^{10}/(qL))+o(P^2),
$$
since the summed Fourier error is $O(P^{2-\eta+4\kappa})$. Choose $D_0$ so this is at most half the column demand. The remaining payments cost at most $T+D+F(U)+\log2$. Consequently
$$
 F_1\ll_\eta P^{10}/L+T+D. \tag{5}
$$

## 3. Four cuts control the other two tiers

This is the extra step. Set
$$
 M_i=2P^{10}L^2(K/L)^i,\qquad
 H_i=F(\{q\text{ in tiers 2 or 3}:W(q)>M_i\}),\qquad 0\le i\le4.
$$
Here $K\ge1$ is fixed and large, and $H_0=0$. At cut $i\ge1$, every counted target exceeds $P^7$ and has $W(q)>P^{10}/L^2$. Count only uncharged suppliers from tiers 2 and 3 with $W(p)\le M_{i-1}$. For each allowed length take $Y=M_{i-1}/m$ in (3) with $b=1$. By the third line of the table and the tier 3 source estimate, their combined count is
$$
 O_\eta\left(\frac{M_{i-1}}{qL}\right)+o(n)
 \le O_\eta(n/K)+o(n).
$$
Choose $K$ so this covers at most half the demand. The remaining half comes from repeats, the Euler row, charged arrows, tier 1, or suppliers above the preceding cut. Hence
$$
 H_i\le 2(T+D+F_1+H_{i-1}+\log 2). \tag{6}
$$
Charging the whole first tier is what avoids the square-root-sized demand at a tier 3 target of a tier 1 source. Four substitutions cost a fixed constant.

Below the fourth cut, partition lengths into $O(L)$ dyadic intervals $[u,2u)$. Bases there are at most $M_4/u$. The prime counting upper bound gives total mass $O((M_4/(uL))uL)=O(M_4)$ per band. This costs $O(P^{10}/L)$ in all. Now (4)–(6) give (1).

For (2), apply abc to $1+(p^m-1)=p^m$. The radical is at most $p(p-1)\operatorname{rad}S_p$, so
$$
 \log(S_p/\operatorname{rad}S_p)
 \le \epsilon m\log p+O(\log p)+O_\epsilon(1).
$$
Sum first, using $m\ge P/2$, and then take $\epsilon$ small enough to absorb the resulting multiple of $F$ into the left of (1). This needs no a priori upper bound for $F$. The [abc input](https://github.com/openai/math/tree/main/preprints/The-abc-conjecture-December-11-2026) is external.

## 4. A consequence using just a power saving

There is also a coefficient-free way to state a necessary condition. Choose $0<\delta<\min(1/20,7\nu/3)$ and take $\eta$ sufficiently small. On the last two lines, $m\le nP^\delta$ implies $B\ll nP^{\delta-7\nu}\le nP^{-\eta}$. Therefore one can replace $D$ by the larger charge consisting of

* first-line arrows with the stated size and inherited congruence, dropping the Fourier condition, and
* second- and third-line arrows with the stated size and congruence restrictions and $m>nP^\delta$, dropping the Fourier condition.

In particular, a dense low-repeat family must put order $P^{10}$ mass on these two kinds combined. This is a restriction on actual routing. It leaves open a large flow from long lengths to short lengths, or one returning via the inherited congruence. No claim about all unbounded exponents is implied.

## 5. Combining the concurrent progression argument with the four cuts

A [concurrent note at cb47969](https://github.com/jacobalansussman/mathslop/commit/cb47969f9d838e1c09d7c43a03ae8bd5860c93c9) gives a different reduction in the same model. There is a useful way to combine the results that avoids imposing a Fourier test on **any** tier 1 incidence, in either direction.

Let $D_*$ count just the third line of the table. Section 3 stands on its own with $D_*$ in place of $D$ since all outputs from tier 1 are charged in full and no target there is in tier 1. Hence
$$
 F\ll_\eta P^{10}/L+F_1+R+D_*.
$$
The elementary bound $F_1\ll P^{10}$ follows by counting all primes up to $P^8$. With rational abc this proves
$$
 F\ll_\eta P^{10}+D_*.
$$
In particular **a bounded ratio** $D_*/P^{10}$ suffices for $R=o(P^{10})$. There is no need for that ratio to tend to zero.

Now suppose $F_1\gg P^{10}$ and take the [progression implication, Theorem 4](../prime-progressions/Progressions.md), as an additional input. With abc, either the arithmetic Kakeya conjecture fails or
$$
 D_*/P^{10}\longrightarrow\infty,\qquad D_*\gg_\eta F.
$$
Indeed any infinite subsequence with bounded ratio satisfies the progression note's two mass hypotheses, giving the claimed counterexamples to arithmetic Kakeya. Otherwise the last display follows from the preceding total bound. Thus if arithmetic Kakeya holds, an attempted escape by large repeats would require an unbounded amount of exceptional middle-source mass in units of $P^{10}$. This is a necessary condition, with no proof here that the escape is impossible. The earlier sections are independent of that progression proof.
