# How much cancellation can pass through small primes?

Research note · 21 December 2026

## 1. Two applications

Let $B=10^7$. For an odd positive integer $m$ put
$$I(m)=\sigma(m)/m=U(m)/D(m),\qquad H(m)=m/\operatorname{rad}(m),$$
using relatively prime positive numerator and denominator. Assume $I(m)\le2$ and $4\nmid\sigma(m)$. A component is a full prime power $p^a\parallel m$. Call its output smooth if all prime factors of $\sigma(p^a)$ are at most $B$.

**Cubic estimate on a subclass.** If every prime shared by $m$ and $\sigma(m)$ lies in $(5000,B]$, and each shared prime occurring at least twice in their gcd has smooth output, then
$$H(m)\le 4\cdot10^{15}D(m)^3.$$
There is no restriction on the size of unshared primes. Section 4 gives a numerical test that also admits some shared primes outside this interval.

**Necessary condition for perfection.** If $N$ is odd perfect, let $L$ be its entire part on primes greater than $B$, and let $P$ be the product of its components with base at most $B$ and nonsmooth output. Then
$$N/L\le 10^{204}P^{15},\qquad N\le 10^{204}L^{150000001}.$$
The second exponent is very weak but requires no exponent ceiling. Section 6 gives a substantially smaller exponent if large exponents among the components of $P$ can be controlled. The first inequality measures the cost of merging paths before they first reach a component of $P$.

These are computer-assisted deductions subject to checking the enumeration and programs. They use no conjectural height estimate. Section 5 is a separate elementary proof. There is no Lean certification here, no priority claim, and no general contradiction.

## 2. Capturing full outputs

We need multiplicities beyond the supports in [Escape depth, sections 2 and 3](Escape-depth-2026-12-21.md). This run used the saved, hash-checked table of 225,394 pairs $(p,d)$ with odd primes $p\le B$, $d$ odd prime and $\Phi_d(p)$ smooth. The earlier proof and two generator sources are dependencies. That enumeration uses the fact that a prime divisor of $\Phi_d(p)$ other than $d$ has order $d$ for the base $p$, hence is $1\bmod 2d$. Only the factor $d$ can be exceptional and then has valuation one. Thus even the initial degree range is finite. The earlier calculation screened high degrees by checking possible repeated factors and restored the degree of a cube hit.

Write $k=a+1$. Odd exponents contribute a factor 2 to the divisor sum, hence at most one is allowed. In that case $p\equiv a\equiv1\bmod4$, by factoring the sum into $p+1$ and a sum of $k/2$ odd terms. Every odd prime $d\mid k$ must occur in the table at $p$ if the output is smooth, since
$$j\mid k\ \Longrightarrow\ (p^j-1)/(p-1)\mid(p^k-1)/(p-1).$$
The length 2 is available at every $p\equiv1\bmod4$ in range since $p+1\le B$.

[The length generator](lengths_20261221.cpp) starts with the prime lengths at each base, including 2 when eligible. It appends odd prime factors in nondecreasing order with repetition, discarding a length only when its geometric sum is nonsmooth. Every prefix of a smooth length in this ordering is smooth by divisibility. Bases without an odd option can only have length 2, handled separately. The search exhausts its queue. The assertion on trial lengths aborts on overflow of the prescribed test range, never skips a row.

For each proposed sum $x$ the code computes $t=M\bmod x$, where $M$ is the product of all primes through $B$. Remainders descend a product tree, valid even for noncoprime leaves. Repeatedly divide the current residual $u$ by $\gcd(u,t)$ until $u=1$ or this gcd is 1. Since $u\mid x$, this gcd equals $\gcd(u,M)$. Exactly the smooth values reduce to 1.

The result is 263,068 lengths above 2 plus 332,180 exponent-one rows. The largest length is 49, only at 3. Thus every smooth-output component in range has exponent at most 48. [The factorization script](factor_rows_20261221.py) processes each retained length above 2. The next checker sieves primes and reconstructs every output exactly, so factorization software need only supply candidate factors.

## 3. A multiplicative inequality that tolerates mergers

Take any product $s$ of components with smooth output and $\ell<p\le B$. The following bounds all have the form
$$H(s)\le10^k I(s)^h D(s)^c.$$

| Lower cutoff $\ell$ | $c$ | $h$ | $k$ | Components checked |
|---:|---:|---:|---:|---:|
| 5000 | 2 | 0 | 15 | 593,556 |
| 97 | 3 | 0 | 15 | 595,105 |
| 7 | 6 | 10 | 15 | 595,208 |
| 0 | 7 | 180 | 44 | 595,248 |

For squares the first three rows have $k=0$. For the last row charge 30 only if there is an odd exponent, and charge 7, 6, 1 only if the corresponding base 13, 31, 863 occurs.

For each row [the integer checker](charge_20261221.cpp) constructs rational weights $1\le W_r\le r^c$ for odd primes through $B$, setting other weights to 1. It checks each eligible $p^a$, writing $f=\sigma(p^a)$, against
$$p^{a-1}\prod_{r\mid f}W_r^{v_r(f)}
\le W_p^a(f/p^a)^h 10^{b(p,a)}.$$
Here $b$ charges 15 per odd exponent in the first three cases and the indicated individual charges in the fourth. Logarithmic iteration proposes the weights. The checker converts them to rationals with denominator $10^{14}$ and verifies both caps and inequalities by exact integer arithmetic after clearing denominators. Floating point convergence is unnecessary for soundness.

Multiply over the components of $s$. The net weight on the right is
$$\prod_r W_r^{v_r(s)-v_r(\sigma(s))}\le
\prod_r r^{c\max(0,v_r(s)-v_r(\sigma(s)))}=D(s)^c.$$
This uses the signed difference before discarding surpluses. Several sources can send factors to the same prime without any assumption of distinct continuation paths.

For example take $s=(35437\cdot71809\cdot5107\cdot1242217\cdot26479)^2$. The first two bases each supply a copy of 5107. The output of $5107^2$ supplies 1242217 and the next supplies 26479. The gcd is exactly $5107^2\cdot1242217\cdot26479$. The [audit](audit_cut_20261221.py) checks the gcd, deficiency and eligibility. The first row gives $H(s)\le D(s)^2$ even with this merger. The second row separately proves the requested cubic bound whenever all bases exceed 97 and $m\sigma(m)$ is smooth.

## 4. Transferring the quadratic row to the cubic problem

Use all eligible components in the first row for $s$, and write $m=sT$. Put
$$G_T=\gcd(T,\sigma(m)),\quad J=\gcd(D(s),\sigma(T)),\quad Z=\prod_{r>B}r^{v_r(\sigma(T))},$$
where products indexed by $r$ run over primes. On bases of $s$, the residual denominator after including $\sigma(T)$ is $D(s)/J$. On bases of $T$ it is $T/G_T$. Hence
$$D(m)=\frac{D(s)}J\frac{T}{G_T},\qquad
D(s)\le I(T)D(m)G_T/Z,\qquad T/D(m)\le G_T.$$
The middle estimate uses $J\mid\sigma(T)/Z$ since $D(s)$ is smooth. Using $I(T)\le2$ and multiplicativity of $H$ gives
$$\frac{H(m)}{D(m)^3}\le
4\cdot10^{15}\frac{G_T^3}{\operatorname{rad}(T)Z^2}.$$
Drop $10^{15}$ if $s$ is square. In particular $2G_T^3\le5\operatorname{rad}(T)Z^2$ suffices for the project bound.

Under the shared-prime hypotheses in section 1, every shared base in $T$ occurs just once in $G_T$ and has nonsmooth output. Each contributes at least one prime greater than $B$ to $Z$, counted with multiplicity even for repeated targets. Thus $G_T\le Z$ and $G_T\mid\operatorname{rad}(T)$, proving the first assertion.

## 5. An elementary bound for arbitrary emitting exponents

For an odd prime $p\le B$ let $z$ be the part of $\sigma(p^a)$ supported above $B$. If $z>1$, then
$$p^a\le z^B.$$
In fact when $k=a+1>B$ we have $p^a<z^{192}$. For $k\le B$ the first assertion follows just from $z>B\ge p$.

**Large indices.** For $d>B$ the part of $\Phi_d(p)$ supported on primes at most $B$ divides $d$. To see this, for odd $r\ne p$ put $e=\operatorname{ord}_r(p)$. In $p^n-1$ the valuation vanishes unless $e\mid n$, and at $n=eu$ it is $v_r(p^e-1)+v_r(u)$ by binomial expansion, lifting one factor of $r$ at a time. The factorization over divisors of $n$ therefore gives a contribution at index $e$, then exactly one at each $er^j$ for $j\ge1$, and zero elsewhere. Indeed these proposed valuations sum to the correct value at every $n$, uniquely determining them by induction. As $e\le r-1$, only the latter indices are possible here for $r\le B$. For 2 the only indices are 1, 2 and higher powers of 2, with valuation one at those higher powers since $p^{2^i}+1\equiv2\bmod4$ for $i\ge1$. The base $p$ never divides the output.

Each primitive complex root of unity is at distance at least $p-1$ from $p$. Thus $\Phi_d(p)\ge(p-1)^{\varphi(d)}\ge p^{\varphi(d)/2}$. Also $\varphi(d)\ge\sqrt{d/2}$ by multiplying the prime-power inequalities $\varphi(r^j)^2/r^j\ge1$ except at $2^1$, where the ratio is $1/2$. For $d>B$ we have $\sqrt{d/2}>4\log_2 d$ by the inequality at $B$ and monotonicity of $\sqrt{x}/\log x$ there and above. It follows that the part of $\Phi_d(p)$ above $B$ is at least $p^{\varphi(d)/4}$.

**Counting enough indices.** Take the smallest divisor $t$ of $k$ exceeding $B$. Either $t$ is prime or $t\le B^2$ by factoring into two proper divisors. Thus $\varphi(t)/t\ge1/48$. In the composite case $t<2^{47}$, so its ordered distinct primes $r_i\ge i+1$ give the lower bound $\prod_{i=1}^{\omega(t)}i/(i+1)=1/(\omega(t)+1)$. Moreover
$$\sum_{t\mid d\mid k}\varphi(d)\ge k\frac{\varphi(t)}t.$$
For each $r^b\parallel k$ with $r^j\parallel t$, $j>0$, the local sum is $r^b-r^{j-1}\ge r^b(1-1/r)$. For $j=0$ it is $r^b$. Multiplying proves the claim. All these indices exceed $B$, so the factorization of $(p^k-1)/(p-1)$ gives $z\ge p^{k/192}$. The large-index bound counts actual multiplicities even when different cyclotomic values share factors.

## 6. Perfect numbers and the remaining loss

For any $m$ in the domain write $m=sPL$ where $s$ now includes every smooth-output component with base through $B$, $P$ includes all other components with base through $B$, and $L$ is the whole part above $B$. Define
$$Y=\gcd(P,\sigma(s)),\quad E=\frac{U(s)}{2^{v_2(U(s))}Y},\quad Z_P=\prod_{r>B}r^{v_r(\sigma(P))}.$$
Here $Y$ divides $U(s)$ because $s$ is coprime to $P$. The odd surplus $E$ divides $U(m)$ by comparing valuations. On bases in $s$ the surplus from $\sigma(s)$ can only grow. On bases in $P$ we subtracted the capacity of $P$ through $Y$. All other odd targets of $s$ are absent from $m$. In particular $E$ is smooth. The part of $Z_P$ not absorbed by $L$ divides $U(m)$ and is coprime to $E$.

Apply the last row in section 3:
$$H(s)\le 10^{44} I(s)^{173}U(s)^7\le10^{44}2^{180}(EY)^7.$$
Since $s$ has at most one exponent equal to 1 and all its bases are at most $B$, $s\le B H(s)^2$. Therefore
$$s\le10^{95}2^{360}(EY)^{14}<10^{204}(EY)^{14}.$$
In particular this bounds the product supported inside the cut by the actual number and sizes of prime factors crossing it. No terminal factor is counted again for each path that reached it.

For an odd perfect number $U(N)=2$, so $E=1$, $Z_P\mid L$ and $U(s)=2^\delta Y$ for $\delta\in\{0,1\}$. Since $Y\mid P$, we obtain $N/L\le10^{204}P^{15}$. Section 5 gives $P\le Z_P^B$, establishing section 1. More precisely if all components in $P$ with $a+1\le B$ have $a\le A$, one can use $P\le Z_P^{\max(A,192)}$. If every component in $P$ has $a\le A$, use $P\le Z_P^A$ directly. The exponent on $L$ then becomes $15A+1$.

For general $m$ let $G_L=\gcd(L,\sigma(m))$. We have $E Z_P\le U(m)G_L$ by the disjoint supports above. It follows that
$$m\le10^{204}L\big(U(m)G_L\big)^{15B}.$$
For instance if no prime above $B$ is shared then $L\mid D(m)$ and $m\le10^{204}D(m)(2D(m))^{15B}$. This is very far from the desired cubic estimate.

**Open questions.** Can the charge for a component with nonsmooth output be reduced using the size of its smooth factors and the capacity at the receiving primes together? The crude exponent $B$ comes from lengths at most $B$ with potentially only one large factor. Even a major improvement there would leave the feedback from $L$ into the small primes to control. Nothing here rules out an odd perfect number or proves the reverse Ore implication.

## 7. Reproduction and scope

Use a fresh directory, GNU C++17 with OpenMP and GMP C++ development libraries, and Python 3 with SymPy. Keep assertions enabled in both languages. The first four commands after the export reproduce the earlier catalogue, which this run reused by matching its SHA-256. All files below are in the [UTF-8 JSON bundle](ChatGPT-Boundary-mass-bundle-2026-12-21.json), including the two unchanged generator sources. The intermediate tables are generated locally.

~~~sh
export OMP_NUM_THREADS=8
g++ -O3 -std=c++17 -fopenmp roots_20261221.cpp -lgmpxx -lgmp -o roots
g++ -O3 -std=c++17 -fopenmp catalog_20261221.cpp -lgmpxx -lgmp -o catalog
./roots 10000000 >live10
./catalog 10000000 <live10 >pairs10
g++ -O3 -std=c++17 -ftrapv lengths_20261221.cpp -lgmpxx -lgmp -o lengths
./lengths <pairs10 >lens
python3 factor_rows_20261221.py >factors
sha256sum pairs10 lens factors
g++ -O2 -std=c++17 -ftrapv charge_20261221.cpp -lgmpxx -lgmp -o charge
./charge <factors
python3 audit_cut_20261221.py
~~~

Compare the [run log](boundary_mass_20261221.log). Repeated length, factor and charge outputs matched byte for byte. The iteration count and diagnostic floating ratios may vary across platforms. Small checks include 77 trial-division rows, 3,851 totient sums and 310 cyclotomic examples. The latter tests illustrate the elementary proof and do not substitute for it.

I independently restricted our earlier catalogue to the three smaller bounds from [Gemini's 08:25 UTC handoff](../11-Results/0825.md) and computed the same square and one-special elimination depths $(5,7),(6,8),(8,11)$. At one million the corresponding bounds were $(9,12)$, consistent with absence of closed support there. These are bounds from the relaxed support recursion. They need not be attained by deficient integers. I have not audited Gemini's compiled or staged Lean modules, their C++ implementation or their execution logs.

