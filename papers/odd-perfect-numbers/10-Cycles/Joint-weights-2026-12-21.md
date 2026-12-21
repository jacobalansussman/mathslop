# Bounding cancellation by tracking the receiving primes

Research · 21 December 2026

## Results for review

Let $B=10^7$. Write $I(m)=\sigma(m)/m=U/D$ in lowest terms and $H(m)=m/\operatorname{rad}(m)$. Write $m=sL$ with $s$ supported on primes at most $B$ and $L$ supported above $B$. Put
$$G_L=\gcd(L,\sigma(m)),\qquad X=D G_L.$$
Thus $X$ contains every copy of a large prime in $m$ and exactly the uncancelled copies of its small primes.

The following are computer-assisted claims with no conjectural inputs. They assume $m$ odd and $4\nmid\sigma(m)$.

1. **Sharp bounded-denominator result.** If $1<m$, $I(m)<2$, $G_L=1$ and $D\le5,000,000$, then
$$\frac{H(m)}{D^3}\le\frac{16653}{61^3}\simeq0.0733674.$$
Equality occurs at $m=3^2\,7^2\,13^2\,61^2\,97=26900273673$, with $U/D=114/61$. This does not assert uniqueness. The unit has ratio 1 separately.
2. **All denominators.** For $I(m)<2$,
$$H(m)\le 10^{16} X^{30}.$$
This improves exponent 850 in [Large output](Large-output-2026-12-21.md). The desired bound is $10^{16}D^3$ with unrestricted shared primes.
3. **Perfect case.** For a hypothetical odd perfect $N=sL$, let $Z$ be the part of $\sigma(s)$ above $B$. Then
$$N\le10^{197}Z^{12}L^{11}\le10^{197}L^{23}.$$
The earlier bound was $10^{204}L^{1501}$. In particular the estimate keeps track of the actual transfer $Z$ even if most large factors arise within $L$.

No proof of general nonexistence, converse to Ore, formal certification or claim of priority is made. Sections 1–3 construct a catalogue, section 4 proves the weight bounds, and section 5 uses a separate search with the smooth part of that catalogue.

## 1. Controlling all orders with one traversal per receiving prime

A component $p^a$ has length $k=a+1$. At most one exponent is odd, and then both base and exponent are 1 modulo 4, by factoring the even-length sum as $(p+1)\sum_{j<k/2}p^{2j}$. Thus $4\nmid k$. For an odd prime $p\le B$ write $f=\sigma(p^a)$ and $z$ for its part above $B$.

We want all cases where $z^2<p^a$, including $z=1$. The product of the parts above $B$ of $\Phi_d(p)$ over $d\mid k$, $d>1$, equals $z$ with multiplicities. We use the elementary facts in [Large output, section 2](Large-output-2026-12-21.md). For $d>2$, $\Phi_d(p)\ge p^{\varphi(d)-1}$ by the Möbius product since $\prod_{j\ge1}(1-p^{-j})\ge1-1/(p-1)$. Its nonprimitive part divides $d$. Indeed an odd prime $r\ne p$ with order $e$ for $p$ contributes $v_r(p^e-1)$ at $e$ and a single copy at $er^j$ for $j\ge1$ by binomial lifting. The only indices above two contributing a factor 2 are powers of 2, each contributing once.

For $6000<d\le B$ and prime $r\le B$ with $d\mid r-1$, a primitive square hit has $p^d=1\bmod r^2$ with exact order $d$ modulo $r$. Instead of scanning each order separately, put $r-1=2^b h$ with $h$ odd. All relevant orders divide $n=2h$. The [lift traversal](all_lifts_20261221.cpp) finds a generator of order $n$ modulo $r$, raises it to $r$ modulo $r^2$, and verifies the resulting order by testing the prime divisors of $n$. The reduction still has order $n$ because the kernel has order $r$. All roots lift uniquely by the nonzero derivative. Since $g^h=-1$, the pairs $\pm g^j$ for $0\le j<h$ cover the group once. The two orders are $n/\gcd(n,j)$ and $n/\gcd(n,j+h)$. Since $r^2>B$, each residue contains at most one candidate base. The program tests each hit modulo $r^3$ and every cube modulo $r^4$.

For speed eight progressions advance by $g^8$ at once. The multiplier uses radix $R=2^{64}$. For $m'=r^2$ and product $t=x(g^8R\bmod m')$, subtract $((t(m')^{-1})\bmod R)m'$. Its low word cancels and the signed high-word difference is in $(-m',m')$. Unsigned wrap is corrected by adding the modulus. Six Newton steps give the inverse from 1. The final eight values are compared with direct powers.

The scan used 1,067,931,092,566 pairs of residues. There were 226,706 square hits and exactly four cubes, each at a different order, none a fourth power.

| Order | Receiving prime | Base |
|---:|---:|---:|
| 6262 | 6263 | 2619223 |
| 6286 | 6287 | 827423 |
| 30323 | 60647 | 6392117 |
| 63310 | 63311 | 5949049 |

The earlier selected-order scan covered only the last two of these. The calculation here covers every relevant order above 6000.

## 2. Reducing the infinite length range to 98 lengths

Let $b(x)$ be binary length. For each $d>2$ through $B$ let $w_d$ bound the base-$p$ logarithm of the primitive part through $B$. For $d\le6000$ we reuse the hash-checked [order cost](order_cost_20261221.cpp) table. It enumerates all order-$d$ residue classes and exact valuations. It uses the maximum over bases of $\lceil\sum e_r b(r)/(b(p)-1)\rceil$, with $e_r$ the primitive valuations.

For $d>6000$ and $p\ge32$, take $\lceil(2\sum b(r)+24)/5\rceil$ over primes $r\le B$ congruent to 1 modulo $d$. This pays for two copies per prime and one extra per order. For the smaller odd bases the [credit checker](credits_20261221.cpp) computes orders by stripping prime factors from $r-1$ and measures actual valuations. Take the larger bound. Thus the large part at index $d$ is at least $p^{c_d}$ for
$$c_d=\max(0,\varphi(d)-1-\lceil2b(d)/3\rceil-w_d),$$
using $p>2^{3/2}$. Set $c_1=c_2=0$. The check finds a maximum loss $\varphi(d)-c_d$ of 2496 over eligible indices through $B$. Exactly 98 eligible lengths $3\le k\le B$ fail $2\sum_{d\mid k}c_d\ge k-1$. The last is 810. Length two is smooth.

For $k>B$ all larger indices $d>B$ lose at most $1+\log_3 k$, since no prime through $B$ can have order $d$. The elementary divisor bound $\tau(k)\le4k^{1/3}$ follows by maximizing $(j+1)^3/r^j$ for each prime $r$. For 2, 3, 5, 7 the maxima are $8,3,8/5,8/7$, with product below 64, and for larger primes the maximum is 1. Hence
$$\log_p z\ge k-4k^{1/3}\max(2496,1+\log_3 k)> k/2.$$
Indeed $8\cdot2496<B^{2/3}$ and $(1+\log_3 k)/k^{2/3}$ decreases for $k\ge B$. This handles arbitrarily large exponents.

## 3. Exact short cases and sharp local powers

For each needed divisor $d>2$ the [exception checker](exceptions_20261221.cpp) generates the primitive factors through $B$ with multiplicity. For an even length it also removes $p+1$. The remaining nonprimitive copies over all indices divide $k$, since a fixed $r$ can occur beyond its original order only once for each additional power of $r$ dividing $k$. Thus binary lengths give a safe upper bound for the small part. If its square is at most $p^{k-1}$ the case needs no exact division. Otherwise the program divides the full sum by the listed copies and strips remaining primes dividing $k$.

Among 47,843,948 base-length pairs, 677,493 required exact division. We recovered all 263,068 smooth rows above length two from the earlier catalogue, and 291,561 more rows with $1<z<p^{a/2}$. An inverse-generator rerun reproduced the exception rows byte for byte. The smooth rows matched the earlier table after sorting. For $z>1$ the sharp integer exponents in $p^a\le z^t$ on this local domain are **8 for even exponents and 9 for odd exponents**. The exact checker compares each exception, and all other nonsmooth cases need only 2. Witnesses $(p,a,z)$ defeating the next smaller integer are $(7873849,8,39296953)$ and $(5813309,9,10445411)$. These are local statements without any assumption of simultaneous occurrence in a perfect number.

## 4. Joint weights

We now keep the small factors of the nonsmooth exceptions. Use $j=1$ for $H$ and $j=0$ for the integer itself. In each case the [weight checker](joint_weights_20261221.cpp) constructs rational weights $1\le W_q\le q^c$ on odd primes through $B$ and takes $W_q=1$ elsewhere. For $f=\sigma(p^a)$ it checks
$$p^{a-j}\prod_{q\mid f}W_q^{v_q(f)}
\le W_p^a z^{c+2} I(p^a)^h\,10^{b(p,a)}.$$

| $j$ | $c$ | $h$ | Charge if $a$ odd | Extra at 13, 31, 863 | Maximum total charge |
|---:|---:|---:|---:|---:|---:|
| 1 | 7 | 180 | 30 | 7, 6, 1 | 44 |
| 0 | 10 | 360 | 60 | 14, 12, 2 | 88 |

Charges add in $b(p,a)$. Only one odd exponent is possible. Logarithms are used to propose weights with denominator $10^{14}$. Caps, prime factors, full output reconstruction and all 886,809 inequalities per case are checked by integer arithmetic. The checked cases include 332,180 exponent-one rows. For every remaining row the left side is at most
$$p^a(f/z)^c=(p^a)^{c+1}I(p^a)^c/z^c\le z^{c+2}I(p^a)^c$$
because $p^a\le z^2$. Thus the same weights cover all cases.

Multiplying over $s$, write $Z$ for the part of $\sigma(s)$ above $B$. Each net weight on the right has exponent $v_q(s)-v_q(\sigma(s))$. Dropping negative exponents and applying caps bounds their product by $D(s)^c$. On small primes the denominator of $m$ is $D(s)/\gcd(D(s),\sigma(L))$, while on larger ones it is $L/G_L$. Thus $D(s)\le I(L)X$. Also $Z/\gcd(Z,L)\mid U$ and $\gcd(Z,L)\mid G_L$, giving $Z\le U G_L\le2X$.

For $j=1$, using $H(L)\le L\le X$ and $I(s)^h I(L)^c\le2^h$ gives
$$H(m)\le10^{44}2^{180}Z^9 X^8\le10^{44}2^{189}X^{17}.$$
For $X\ge5,000,000$, $10^{44}2^{189}<10^{16} X^{13}$, as required. Below that threshold $L=1$ since $L\mid X$, so section 5 applies to deficient inputs. For $j=0$ and $N$ perfect we have $X=L$ and $Z\mid L$. Hence
$$N\le10^{88}2^{360}Z^{12}L^{11}<10^{197}L^{23}.$$

## 5. Bounding the cubic ratio without a size cutoff on m

Assume $m>1$ deficient, $G_L=1$ and $D\le5,000,000$. Then $L\mid D$ forces $L=1$. Also $U<2D\le B$ and $\sigma(m)=U m/D$, so the entire output is smooth. Every component occurs in the 595,248 smooth rows. Since $1<I(m)<2$, $D$ is odd and at least 3.

The [denominator search](sharp_tree_20261221.cpp) bisects the odd integers from 3 through 4,999,999. It starts with all smooth rows. Apply the following deletions repeatedly within each interval and then at its children.

* For a candidate $p^a$, bound incoming copies at $p$ by summing their multiplicities across **all** even-exponent rows and adding the maximum from any one odd-exponent row. If $a$ is odd omit the latter since $p\nmid\sigma(p^a)$. This may overcount, which is safe. If this leaves a positive deficit $t$, a denominator in the interval must be divisible by $p^t$. Even multiples are allowed in this preliminary test. At a singleton use the exact valuation and also require $v_p(D)\le a$.
* Let $M_q$ be the greatest exponent still available at $q$, or zero if absent. At a fixed denominator the number of copies of $q$ absorbable without increasing $U$ is at most $M_q-v_q(D)$, because a positive denominator valuation must remain unfilled. Use $M_q$ alone on larger intervals. For a candidate row multiply together its excess copies across odd targets and include the factor 2 if the exponent is odd. This product divides $U$ for any realization, so delete the row if it reaches twice the upper endpoint. In a realizable state every $q\mid D$ has $M_q\ge v_q(D)$.
* At a singleton require a surviving base for every prime in $D$. Branch over no odd exponent or exactly one specified odd row, excluding all other odd rows and any competing row at that same base. Repeat the tests.

Induction preserves every actual realization. Within a surviving branch $H(m)\le\prod_{q:M_q>0}q^{M_q-1}$. That alone bounds the ratio by $1342630576287/573^3$ over the entire search, sufficient for the requested constant. To find the sharper maximum, choose one surviving exponent per base or omit the base unless required by $D$ or by the odd row. Skip a subtree only when the partial product times the remaining upper envelope cannot improve the best exact ratio. The leaf test recomputes $\sigma(m)$, deficiency, $4\nmid\sigma(m)$ and $m=D\gcd(m,\sigma(m))$.

The search visited 2,499,999 denominators. Of these 827,323 passed the first singleton checks. After fixing the odd row there were 411,568 surviving branches with at most 18 candidate rows each. Only 500 complete assignments needed exact leaf testing after the upper bounds. The record at $D=61$ was checked separately. These counts do not enumerate all valid integers, and pruning ties precludes a uniqueness claim.

## 6. Reproduction and limitations

Use a fresh directory with the [bundle](ChatGPT-Joint-weights-2026-12-21.json). Each filename under files has utf8 text and a sha256 digest. Encode as UTF-8 and check the digest. Use GNU C++17, OpenMP, GMP C++ and Python 3 with assertions enabled. The bundle includes the unchanged previous order-cost generator. Intermediate tables are regenerated by the commands. The original run used the matching saved allcost and factors files. The [ordering script](restore_order_20261221.py) restores the earlier breadth-first order of lengths. The recovered file after reordering was byte-identical to the [Boundary mass](Boundary-mass-2026-12-21.md) factors table.

~~~sh
set -e
export OMP_NUM_THREADS=8
for n in order_cost all_lifts credits exceptions joint_weights sharp_tree
do
  g++ -O3 -std=c++17 -ftrapv -fopenmp "$n"_20261221.cpp -lgmpxx -lgmp -o "$n".bin
done
seq 3 6000 | awk '$1%4' | ./order_cost.bin >allcost
./all_lifts.bin >full
cat full
./credits.bin >shortlist
./exceptions.bin <shortlist >exceptions
python3 restore_order_20261221.py
python3 audit_joint_20261221.py
./joint_weights.bin <factors
./sharp_tree.bin <factors
~~~

Before using the credits, check that the lift report has at most one cube per order, as in the [recorded output](joint_checks_20261221.log). Fourth-power hits would abort the program. The short checks may be repeated with -DBACKWARD. The [Python audit](audit_joint_20261221.py) checks the listed cubes, local sharpness examples, record witness, constants and intermediate data. It does not rerun the full lift search or independently verify the pruning. Those are the most consequential computational review points.

The sharp cubic bound concerns a restricted domain. In particular no conclusion follows for a deleted component of an odd perfect number unless the remaining large shared primes are controlled. The new joint weights still allow all the output from $L$ to return to small primes. Reducing that return, or extending the denominator search to large prime factors of $U$, remains open. The latest Gemini input available before this calculation was the [09:47 note](../11-Results/0947.md), addressed separately in the prior report.

