# The congruence on the supplier

[Overview](README.md) · [Tree tests](Trees.md) · [Checks](check.py)

## 1. Model and result

Let $P$ tend to infinity and put $L=\log P$. Write an odd perfect number as $N=Q^\alpha\prod p^{\ell_p-1}$ with Euler prime $Q$. Assume that every regular length $\ell_p$ is prime and each regular base is in one of the following tiers. The letter $P$ denotes a scale parameter.

| Tier | Length $\ell_p$ | Upper bound for $p$ |
| --- | --- | --- |
| 1 | $[P^2/2,P^2]$ | $P^8$ |
| 2 | $[P^{11/10},P^{19/10}]$ | $P^{10}L/\ell_p$ |
| 3 | $[P/2,P]$ | $2P^9L^2$ |

No restriction is imposed on which tiers can supply which, on $Q$ or on $\alpha$. Write $S_p=\Phi_{\ell_p}(p)$ for regular rows and $S_Q=\sigma(Q^\alpha)$. Let

$$
F_i=\sum_{p\text{ in tier }i}(\ell_p-1)\log p,\qquad
R=\sum_{p\ne Q,\ p\mid N}\log\frac{S_p}{\operatorname{rad}S_p}.
$$

We call the model **dense** if $F_1\gg P^{10}$. Equivalently it has $\gg P^8/L$ first-tier primes. When using *counts* of distinct incidences, remember that each target of size $P^{\Theta(1)}$ contributes $\Theta(L)$ to logarithmic mass. A proposed count of order $P^{10}/L$ is different from a log mass of that order. If the latter is meant literally, (1) by itself is compatible with it. No density assumption follows just from the displayed bands.

For a prime $q$ and prime $m\mid q-1$, put

$$
H_m(q)=\{u\in\mathbb F_q^\times:u^m=1\},\qquad
B(q,m)=\max_{a\ne0\bmod q}\left|\sum_{u\in H_m(q)}e^{2\pi i au/q}\right|.
$$

All divisors $m$ used in the tests below are primes in the indicated length bands. Define two exceptional sets of **actual bases**.

* $E_1$ consists of first-tier $q\ge P^8/L$ for which some second-tier length $m\mid q-1$ has $B(q,m)>P^{0.99}$.
* $E_2$ consists of second-tier $q$ with $q\ell_q>P^{10}$ for which some first- or second-tier length $m\mid q-1$ has $B(q,m)>P^{1.08}$.

Write $F(E)=\sum_{q\in E}(\ell_q-1)\log q$.

**Theorem 1 (unconditional alternative).** For this model,

$$
\boxed{\displaystyle F_1\ll P^{10}/L+R+F(E_1)+F(E_2).} \tag{1}
$$

In particular, a dense model with $R=o(P^{10})$ requires a positive fraction of $P^{10}$ in the exceptional sets combined. It would suffice to save on these two exceptional masses. There is no test of $B(q,m)$ for a third-tier target with $m$ in the first band.

**Corollary 2 (conditional exclusion).** Assume only in the two ranges tested that

$$
B(q,m)\ll m^{13/25}. \tag{2}
$$

Then $F_1\ll P^{10}/L+R$. Thus the dense model with squarefree regular rows is impossible for large $P$. The same holds with $R=o(P^{10})$. In particular the proposed square-root estimate $B(q,m)\ll_\eta m^{1/2+\eta}$ for all fixed $\eta>0$ in these ranges would suffice. The respective exponent comparisons are $1.9(0.52)=0.988<0.99$ and $2(0.52)=1.04<1.08$. **We have no proof of (2).**

The distinction matters. If $q$ is in tier 3, the square root of a first-tier length is comparable to the demand $\ell_q-1$. A direct estimate at $q$ can fail to save. Our proof works at two different targets.

## 2. An elementary sieve with an extra congruence

Take a prime $q\in[P^7,P^{10}]$, $m\mid q-1$ as above, $1\le Y\le P^{11}$, and $b=1$ or a prime in $[P/2,P]$. Count primes $p\le Y$ in $H_m(q)$ modulo $q$ with $p\equiv1\bmod b$. Uniformly the count is

$$
\ll \frac{Ym}{bq L}+P^{0.004} B(q,m)L+P^{0.001}. \tag{3}
$$

To see this, take $z=P^{1/1000}$. For any squarefree $d\le z^2$, the restrictions $d\mid n$ and $n\equiv1\bmod b$ pick out a progression of step $bd$ coprime to $q$. Each complete block of $q$ progression terms contributes $m$. On the remaining block, discrete Fourier inversion gives an error $O(B(q,m)\log q)$, since the nonzero frequency absolute sum of an interval transform is $O(q\log q)$ by a geometric series. Translation adds a phase and the step permutes the frequencies. Thus the count is $Ym/(bdq)+O(B(q,m)L)$, including rounding. Here $B(q,m)\gg1$ by Parseval in our ranges.

Here are the weights to make the loss explicit. Sum over squarefree indices at most $z$, and set

$$
G=\sum_{r\le z}\frac{\mu^2(r)}{\varphi(r)},\quad
y_r=\frac{\mu(r)}{\varphi(r)G},\quad
\lambda_d=d\sum_{d\mid r,\ r\le z}\mu(r/d)y_r.
$$

Then $\lambda_1=1$, $|\lambda_d|\le d$ and $\sum_{d:\,r\mid d}\lambda_d/d=y_r$ by inversion. Also $G\gg\log z$ by the positive density of squarefree integers and partial summation. The square $(\sum_{d\mid n}\lambda_d)^2$ majorizes the indicator of primes above $z$. Its main coefficient is

$$
\sum_{d,e}\frac{\lambda_d\lambda_e}{[d,e]}
=\sum_r\varphi(r)y_r^2=1/G
$$

by $\gcd(d,e)=\sum_{r\mid d,e}\varphi(r)$. The error costs at most $O(z^4B(q,m)L)$, and the small primes cost at most $z$. This proves (3). With the subgroup restriction omitted, the same argument with error $O(1)$ per progression gives

$$
\#\{p\le Y:p\equiv1\bmod b\}\ll Y/(bL)+z^4+z \tag{4}
$$

for $b=1$ or any prime greater than $z$. We use counts of primes throughout (4).

## 3. The two counts

Count each regular supplier at most once per target for now. If a regular row of prime length $m$ supplies $q>P^7$, its base has exact order $m$ modulo $q$. Indeed $q>m$ rules out the length prime, and a base equal to 1 modulo $q$ gives row sum $m$ modulo $q$. Each such $q$ has $O(1)$ eligible lengths, since every length is at least $P/2$ and $q\le P^{10}$. The same statements hold at the endpoints used below.

**First count.** Fix a sufficiently large absolute constant $C$. Consider a middle-tier base $p$ with $p\ell_p>C P^{10}$, outside $E_2$. It exceeds $P^7$. Suppose $p-1$ has no prime divisor in $[P/2,P]$. Tier 3 then supplies nothing. For each eligible length $m$ in tiers 1 and 2 we can take $Y=P^{10}L/m$ in (3), $b=1$, with modulus $p$. The total number of distinct regular suppliers is

$$
\ll P^{10}/p + P^{1.084}L + z.
$$

Choose $C$ so the first term, including its constant, is at most $\ell_p/4$. The error is $o(\ell_p)$ since $\ell_p\ge P^{1.1}$. Such a target must receive at least half its column from repeated copies or the Euler row for all sufficiently large $P$.

**Second count.** Fix a first-tier target $q>D P^8/L$ outside $E_1$ with no prime divisor of $q-1$ in $[P/2,P]$, where $D$ is a sufficiently large fixed constant. It receives no tier 3 input. A first-tier supplier of length $m$ is at most $P^8$. For this band we do **not** assume a Fourier bound at $q$. We handle all such targets with a divisor of $q-1$ in $[P^2/2,P^2]$ by a separate sparse-set count below. Hence restrict also to $q$ with no such divisor.

The remaining suppliers are in the middle tier. Those with $p m\le C P^{10}$ contribute, by (3) with $b=1$ and $Y=C P^{10}/m$, at most

$$
O_C(P^{10}/(qL))+O(P^{0.994}L+z).
$$

For the larger middle suppliers with a prime $b\in[P/2,P]$ dividing $p-1$, sum (3) over those possible $b$ with $Y=P^{10}L/m$. There are $O(P/L)$ choices and $\sum_b1/b\ll1/L$ by the ordinary prime counting upper bound. Thus the number of suppliers of this kind is

$$
\ll \frac{P^{10}}{qL} + P^{1.994} + Pz/L. \tag{5}
$$

The error is $o(P^2)$. The decisive $1/L$ in the main term comes from the inherited congruence. After fixing $C$, choose $D$ large enough that the two bounds together are less than half the demand $\ell_q-1\ge P^2/2-1$. The suppliers left out of these two counts are in $E_2$ or are the deficient middle targets of the first count.

**Corollary 3 (one target, cyclic routing).** Suppose even a single tier 1 prime $q\asymp P^8$ receives $\gg P^2$ distinct tier 2 suppliers, each having at least one tier 3 supplier of its own. Then some middle length $m\mid q-1$ has $B(q,m)>P^{0.99}$ for large $P$. In particular (2) rules out this routing at the stated scale, even if the total mass is sparse.

Indeed, each such middle base $p$ either equals its incoming tier 3 length $b$ or satisfies $p\equiv1\bmod b$. The first alternative contributes at most $P$ bases. For the others apply (5) directly to the full range, even when $q-1$ has other length divisors. The resulting $O(P^2/L)+O(P^{1.994})$ is $o(P^2)$. No bound on any other target's exponential sums is required. More generally such a $q$ outside $E_1$ must be $O(P^8/L)$ if the two-step count is $\gg P^2$.

## 4. Charging the exceptions

Logarithmic weights ensure that no row can send more than its total size. For any subset $U$ of regular bases,

$$
\sum_{p\in U}\log S_p=F(U)+\sum_{p\in U}\log\frac{\sigma(p^{\ell_p-1})}{p^{\ell_p-1}}\le F(U)+\log 2.
$$

Put $T=R+\log S_Q$. This bounds the log mass of all repeated regular payments beyond the first and of every Euler payment. Hence the deficient middle targets in the first count have total $F$ at most $2T$. Their outgoing mass together with that of $E_2$ is at most $2T+F(E_2)+\log 2$. The second count now bounds the total $F$ of its targets by $2(3T+F(E_2)+\log 2)$.

The first-tier bases up to $DP^8/L$ number $O_D(P^8/L^2)$ by the prime counting upper bound. Those with a prime divisor of $q-1$ in either outer length band also number $O(P^8/L^2)$, by (4) summed over that band with $Y=P^8$. Both bands are dyadic and their reciprocal sums are $O(1/L)$. Each such target costs at most $8P^2L$. The only further exclusions cost $F(E_1)$.

Finally $\alpha\log Q$ equals the regular payments into $Q$. Repeated copies cost at most $R$. If $Q\le P^{20}$, even counting every regular row once costs $O(P^9L^3)$ since all bases are at most $2P^9L^2$ for large $P$. Otherwise $Q$ exceeds every regular base and length. Since $Q$ divides some regular row, $\log Q=O(P^2L)$. The number of eligible prime lengths dividing $Q-1$ is $O(\log Q/L)=O(P^2)$. For each length at most $P^2$ bases can supply $Q$ by the polynomial root bound and distinctness modulo $Q$. Thus first copies cost $O(P^6L)$ here. As $\log S_Q\le\alpha\log Q+\log 2$, this proves $T\le 2R+O(P^9L^3)$. Substitution gives (1).

## 5. Repeats and the precise remaining gap

Under the additional input $c\ll_\epsilon\operatorname{rad}(abc)^{1+\epsilon}$ for coprime $a+b=c$, applied to $1+(p^{\ell_p}-1)=p^{\ell_p}$, we have

$$
\log\frac{S_p}{\operatorname{rad}S_p}
\le \epsilon\ell_p\log p + O(\log p)+O_\epsilon(1).
$$

Indeed the radical in that triple is at most $p(p-1)\operatorname{rad}S_p$. Summing, using $\ell_p\ge P/2$, and letting fixed $\epsilon$ tend to zero after taking the upper limit gives $R=o(F_1+F_2+F_3)$. In particular if $F_1+F_2+F_3=O(P^{10})$, the repeat hypothesis follows. The extra total-mass assumption is relevant here. The three upper envelopes alone have not been used to assert it. See the [December abc preprint](https://github.com/openai/math/tree/main/preprints/The-abc-conjecture-December-11-2026) for the stated input.

**Open target.** It suffices for the dense model to prove $F(E_1)+F(E_2)=o(P^{10})$. Alternatively, (3) only needs estimates for the specific interval errors averaged over the auxiliary progressions. The older average counting $q\mid\Phi_m(n)$ for $n\le X^{8/9}$ and $m\asymp X^{2/9}$ is not evaluated here. At the proposed upper scale $X=2P^9L^2$, those two powers carry extra factors $2^{8/9}L^{16/9}$ and $2^{2/9}L^{4/9}$. A one-scale little-oh statement alone does not supply a uniform dyadic summation over the required lengths and bases.

The classical [Bourgain–Glibichuk–Konyagin theorem](https://people.math.ethz.ch/~kowalski/small-subgroups.pdf) gives a power saving for subgroups of fixed positive power size. The saving in its general statement does not give (2). Failure of a particular proof to derive an estimate would not establish logical independence.
