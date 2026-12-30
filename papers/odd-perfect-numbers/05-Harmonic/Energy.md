# Counting divisibilities by additive energy

**Jacob Sussman** · AI-assisted proof draft for review

Let $N>1$ be odd and harmonic, meaning that the harmonic mean $N\tau(N)/\sigma(N)$ of its divisors is an integer. This includes every odd perfect number. Indeed $\sigma(N)=2N$ would make the mean $\tau(N)/2$, an integer since an odd square has odd divisor sum and every nonsquare has an even number of divisors. Write $P$ for the largest prime factor of $N$, $H=\log(2P)$ and $J=\log(2H)$. For primes $p,q\mid N$, set
$$
 a_p=v_p(N),\qquad n_p=a_p+1,\qquad S_p=\frac{p^{n_p}-1}{p-1},
 \qquad m^0_{pq}=v_q(S_p).
$$
Write $I=\#\{(p,q):m^0_{pq}>0\}$ and $S=\sum_{p\mid N} n_p$.

**Theorem.** With absolute implied constants and some absolute $c>0$,
$$
 I\ll P^{3/2-1/8000},\qquad
 S+\log N\ll P^{3/2}\exp(-cH/J).
 \tag{1}
$$

The first estimate saves a fixed power in the number of distinct divisibilities. The second saves more than any fixed power of $\log P$ in the size bound of [Height](Height.md). Its exponent saving tends to zero. Section 6 gives a separate fixed power estimate for size under an additional hypothesis. These estimates allow arbitrarily large $P$ and do not settle existence.

The main observation is that many repeated occurrences of the same order would give a set of products with conflicting additive energies. Two common target primes give an upper bound by reduction modulo their product. All the other targets together give a lower bound by Fourier analysis. To pass to exponents, a second argument compares small positive powers of the entries along rows and columns.

## 1. A bound for arbitrary row labels

We first give the combinatorial result separately. Let $p$ run over any subset of the primes at most $P$, with an integer label $1\le n_p\le P^C$ for some fixed $C$. Consider pairs of distinct primes $p,q$ with $q\le P$ such that
$$
                         d=\operatorname{ord}_q(p)\mid n_p.
$$
The number of such pairs is $O_C(P^{3/2-1/8000})$. The bound applies to any subcollection of the pairs.

Write $\varepsilon=1/4000$ and $T=P^{1/2-\varepsilon}$. Suppose that there are at least $P^{3/2-\varepsilon/2}$ pairs for arbitrarily large $P$. We use $\tau(m)\le P^{o(1)}$ uniformly for $m\le P^{\max(C,1)}$. Indeed, for any $\eta>0$ one has $b+1\le \ell^{\eta b}$ for all integers $b\ge0$ and all sufficiently large primes $\ell$. For each of the finitely many smaller primes the ratio is bounded over $b$, giving $\tau(m)\ll_\eta m^\eta$.

Perform three deletions.

1. Discard $d<T$. At $q$ there are at most $\tau(q-1)$ possible orders, each with at most $T$ residue classes. Each class contains at most $2P/q$ positive integers up to $P$. The total cost is at most $PT P^{o(1)}$ by the harmonic sum.
2. Discard $q<P^{1-2\varepsilon}$. For each remaining label pair $(p,d)$ we have $d\mid n_p$ and $q\equiv1\pmod d$. This costs at most $P^{1-2\varepsilon}/T=T$ targets per label pair. There are at most $P^{1+o(1)}$ label pairs.
3. Discard label pairs $(p,d)$ with fewer than $T$ remaining targets, again at cost $\le PT P^{o(1)}$.

At least half the original pairs remain for large $P$. Each surviving order satisfies $T\le d\le P/T$ since it has at least $T$ targets congruent to $1$ modulo $d$. Fix one order $d$ occurring on at least $P^{1-2\varepsilon}$ pairs by averaging over the at most $P/T$ possible orders.

Let $A$ be its suppliers $p$ and $\mathcal Q$ its targets $q$, retaining the surviving incidences of order $d$. We have
$$
 |\mathcal Q|\le P/d\le P^{1/2+\varepsilon},
 \qquad |A|\ge P^{1/2-3\varepsilon},
 \qquad \deg(p)\ge T\quad(p\in A).
$$
For each $q\in\mathcal Q$, let $G_q$ be the multiplicative subgroup of order $d$ in $\mathbb F_q^\times$. Every incident $p$ reduces into $G_q$.

Count triples consisting of a supplier and two distinct incident targets. Some two targets $q_1,q_2$ have a common set $A'\subseteq A$ of suppliers satisfying
$$
 P^{1/2-7\varepsilon}\ll |A'|
 \qquad\text{and}\qquad |A'|\ll P^{1/2+3\varepsilon}.
 \tag{2}
$$
The lower bound follows from $|A|T^2/|\mathcal Q|^2$ up to a constant. The upper bound counts the $d$ classes in $G_{q_1}$ with at most $2P/q_1$ representatives each. Write $r_q$ for the number of suppliers in $A'$ incident to $q$. Since $\sum_q r_q\ge |A'|T$ and $r_q\le |A'|$, at least $T/2$ targets have
$$
 r_q\ge |A'|T/(2|\mathcal Q|)\gg P^{1/2-9\varepsilon}.
 \tag{3}
$$

## 2. Incompatible estimates for the product set

Let $B=\{p p':p,p'\in A'\}$ be a set of integers, with each product counted once. Then $B\subseteq[1,P^2]$ and $|B|\ll P^{1+6\varepsilon}$. For a finite set $X$ in an additive group let
$$
 E(X)=\#\{(x_1,x_2,x_3,x_4)\in X^4:x_1+x_2=x_3+x_4\}.
$$

**Upper bound.** We use [Murphy, Rudnev, Shkredov and Shteinikov, Theorems 1.4 and 6.5](https://www.numdam.org/item/10.5802/jtnb.1095.pdf), also [preprint, Theorems 3 and 5](https://arxiv.org/pdf/1712.00410). For a multiplicative subgroup $G\subset\mathbb F_q^\times$ of size $d\ge2$ these give
$$
 E(G)\ll
 \begin{cases}
 d^{49/20}(\log d)^{1/5},&d\le\sqrt q,\\
 (\log d)^{1/4}\max\big((d^{104}/q^3)^{1/40},(d^{68}/q^5)^{1/24}\big),
       &\sqrt q\le d\le q^{2/3}.
 \end{cases}
$$
Here $q\ge P^{1-2\varepsilon}$ and $d\le P^{1/2+\varepsilon}<q^{2/3}$. The three powers of $P$ in these bounds have exponents at most
$$
 \frac{49}{40}+\frac{49}{20}\varepsilon,\qquad
 \frac{49}{40}+\frac{11}{4}\varepsilon,\qquad
 \frac{29}{24}+\frac{13}{4}\varepsilon,
$$
respectively. Thus $E(G_q)\le P^{49/40+3\varepsilon+o(1)}$.

Every element of $B$ reduces into $G_{q_1}\times G_{q_2}$, since both factors do. Each residue pair has at most $1+P^2/(q_1q_2)\le 2P^{4\varepsilon}$ representatives by the Chinese remainder theorem. Reducing additive quadruples in both coordinates gives
$$
 E(B)\le (2P^{4\varepsilon})^4 E(G_{q_1})E(G_{q_2})
       \le P^{49/20+22\varepsilon+o(1)}.
 \tag{4}
$$

**Lower bound.** Put $f(x)=\sum_{b\in B}\exp(2\pi i b x)$. For each $q$ satisfying (3), at least $r_q^2/2$ distinct elements of $B$ reduce into $G_q$, by uniqueness of factorization into primes. If $u_s$ counts the elements of $B$ in class $s$ modulo $q$, then orthogonality and Cauchy–Schwarz give
$$
 \sum_{a=1}^{q-1}|f(a/q)|^2
 =q\sum_{s\bmod q}u_s^2-|B|^2
 \ge \frac{q r_q^4}{4d}-|B|^2
 \gg qP^{3/2-37\varepsilon}.
$$
The subtracted term is $O(P^{2+12\varepsilon})$, smaller than the first term, which is $\gg P^{5/2-39\varepsilon}$. Applying Cauchy–Schwarz once more, each such target contributes $\gg qP^{3-74\varepsilon}$ to the fourth moment. Hence
$$
 \sum_{q\in\mathcal Q}\sum_{a=1}^{q-1}|f(a/q)|^4
                    \gg P^{9/2-77\varepsilon}.
 \tag{5}
$$

For completeness the required large sieve bound follows from spacing. All the fractions in (5) are distinct and separated by at least $P^{-2}$ on the unit circle. Around each take an interval of length $P^{-2}$. The value of $|F|^2$ at its center is at most the interval average plus the integral over the interval of $2|F F'|$. Take $F=f^2$, of degree at most $2P^2$. Summing over the disjoint interiors and using Parseval gives
$$
 \sum_{q\in\mathcal Q}\sum_{a=1}^{q-1}|F(a/q)|^2
 \le P^2\|F\|_2^2+2\|F\|_2\|F'\|_2
 \ll P^2\|F\|_2^2 = P^2 E(B),
$$
since $\|F'\|_2\le 4\pi P^2\|F\|_2$. By (4) this is at most $P^{89/20+22\varepsilon+o(1)}$, contradicting (5) because $99\varepsilon<1/20$. This proves the arbitrary-label bound.

## 3. Trimming the columns of an odd harmonic number

Write $\sigma(N)/N=U/V$ in lowest terms and put $\beta=\log U$. The integral harmonic mean gives $U\mid\tau(N)$, so $\beta\le\sum_p\log n_p$. Trim the nonnegative integers $m^0_{pq}$ by removing just the excess over $a_q$ in each column, in any order. Call the remaining entries $m_{pq}$ and put $b_p=\log S_p-\sum_q m_{pq}\log q$. The discarded factors, including every prime outside $N$, multiply to $U$, and the deficits correspond to $V$. Thus
$$
 \sum_p m_{pq}\le a_q,\qquad b_p\ge0,\qquad
 \sum_p b_p=\beta,\qquad
 \sum_q\bigg(a_q-\sum_p m_{pq}\bigg)\log q=\log V\le\beta.
 \tag{6}
$$
For an odd perfect number no entry needs trimming, $\beta=\log2$ and the column sums are exactly $a_q$.

Every originally occupied position has $p\ne q$ and $d=\operatorname{ord}_q(p)\mid n_p$. For odd $q$, lifting the exponent gives
$$
 m_{pq}\le m^0_{pq}\le v_q(p^d-1)+v_q(n_p).
 \tag{7}
$$
In fact raising $1+q^j u$, $j\ge1$, $q\nmid u$, to the power $q$ raises the valuation of its difference from $1$ by exactly one by the binomial theorem. A power prime to $q$ leaves it unchanged. Apply this to $p^d$ and then allow for the denominator $p-1$.

Write $L=\log N$. Multiplying (7) by $\log q$ and summing gives $L-\log V\le P^3H+\sum_p\log n_p$ since $d\le P$ and there are at most $P^2$ pairs. Thus $L\le P^3H+2\sum_p\log n_p$. As $\log n\le(n-1)\log3/4+O(1)$, twice the sum is at most $L/2+O(P)$. It follows that $L\ll P^3H$, $\log n_p\ll H$ and $\beta\ll PH$. The polynomial label hypothesis holds with an absolute $C$. Applying Sections 1–2 to the originally occupied positions proves the estimate for $I$ in (1). Set $\delta=1/8000$.

We record two consequences of packing distinct products into the roots of unity at one column. Call entries $m_{pq}>P^{2/5}$ large. Write
$$
 W_p=\sum_{q:\,m_{pq}\le P^{2/5}}m_{pq},\qquad W=\sum_p W_p .
$$

* For all sufficiently large $P$ each column has at most two large entries. Its second largest entry is $O(H\sqrt P)$, with missing entries taken as zero.
* We have $W\ll HP^{3/2-\delta}$.

To see this, take a constant $K$ with $v_q(n_p)\le KH$ for all $p,q$. If $m_{pq}\ge t>KH+1$, then $p^{q-1}\equiv1\pmod{q^s}$ for $s=\lfloor t-KH\rfloor$, by (7). There are only $q-1$ roots of $X^{q-1}=1$ modulo $q^s$, since every nonzero class modulo $q$ lifts uniquely at each step by its nonzero derivative.

If $j=2$ or $3$ suppliers all reach $t$, form products of these primes with independent exponents between zero and $\lfloor q^{1/j}\rfloor$. More than $q$ distinct integers result, of log size at most $j q^{1/j}H$. They cannot all be smaller than $q^s$. This gives $t\ll Hq^{1/j}$ and proves the first assertion.

For $t=(K+25)H$, every product of at most 20 suppliers reaching $t$, allowing repetitions, is smaller than $q^s$ for large $P$. If there are $h$ suppliers, $\binom{h+20}{20}\le q-1$, so $h\ll P^{1/20}$. Therefore
$$
 W\ll H I+P\cdot P^{1/20}P^{2/5}\ll HP^{3/2-\delta}.
 \tag{8}
$$

## 4. What remains after removing two targets

For any trimmed row, delete at most two occupied positions. We claim
$$
 n_p\ll H^3\bigg(H+b_p+\sum_{q\ \mathrm{remaining}}m_{pq}\log q\bigg).
 \tag{9}
$$
Write $n=n_p$ and let $A=(p^n-1)/\prod_{q\ \mathrm{deleted}}q^{m_{pq}}$, an integer at least $p-1$. The nonzero linear form
$$
 -n\log p+\sum_{q\ \mathrm{deleted}}m_{pq}\log q+\log A=\log(1-p^{-n})
$$
has absolute value at most $2p^{-n}$. Apply [Bugeaud, Theorem 1.1, inequality (1.2)](https://arxiv.org/pdf/2209.00275#page=2) to at most four positive rational integers, with field degree one. The last coefficient is $1$. The logarithm of the largest absolute coefficient or $3$, whichever is larger, is $O(H)$ by Section 3 and (6). Each height factor is $\max(1,\log x)$ for the integer $x$ in question. Hence
$$
 n\log p-\log 2\ll (\log p) H^2\max(1,\log A)H.
$$
Now $\log A=\log(p-1)+b_p+\sum_{q\ \mathrm{remaining}}m_{pq}\log q$, which proves (9).

Put
$$
 X=P^{1/2-\delta/2},\qquad Y=P^{1/2-\delta/4},
 \qquad \theta=\frac{1}{100J}.
$$
Call a row good if $n_p\ge X$ and $W_p+b_p<n_p/H^6$. At any good row (9) leaves at least $n_p/H^5$ in unweighted entries after deleting the two largest large entries, or all large entries if there are fewer. Indeed $H+b_p=o(n_p/H^3)$ uniformly on good rows, and each $\log q\le H$. At least $3u$ therefore remains in large entries alone, where $u=n_p/H^6$.

If the second largest large entry is at least $u$, the two deleted entries contribute at least $2u^\theta$ to the $\theta$-moment, and the remaining large entries contribute at least $(3u)^\theta$ by subadditivity. Otherwise each remaining large entry $m$ has $m^\theta\ge m u^{\theta-1}$, again yielding at least $3u^\theta$ in total. Thus at a good row
$$
 \sum_{q:\,m_{pq}>P^{2/5}}m_{pq}^\theta
 \ge 3H^{-6\theta} n_p^\theta\ge \tfrac52 n_p^\theta .
$$
In each column the corresponding sum is at most $2n_q^\theta$ by (6) and Section 3. Summing in both directions gives
$$
 \sum_p n_p^\theta\le5\sum_{p\ \mathrm{not\ good}} n_p^\theta
 \le5\big(P X^\theta+H^6 (W+\beta) X^{\theta-1}\big)
 \ll P X^\theta ,
$$
where $H^6(W+\beta)\ll P X$ by (8) and $\beta\ll PH$. In particular
$$
 \#\{q:n_q\ge Y\}\ll P(X/Y)^\theta
        =P\exp\big(-\delta\log P/(400J)\big).
 \tag{10}
$$

## 5. Converting the count to total size

Set $w_{pq}=m_{pq}\log q$, $R_p=\sum_q w_{pq}$, $C_q=\sum_p w_{pq}$ and $D=\sum_q(C_q-\max_p w_{pq})$. By (6),
$$
 R_p-C_p=\log(S_p/p^{a_p})+(a_p\log p-C_p)-b_p,
 \qquad \sum_p|R_p-C_p|\le2\beta.
$$
Indeed the first two terms on the right are nonnegative and their sums add to $\log(U/V)+\log V=\beta$.

For entries $t_i\ge0$ of total $T_0$ define $\mathcal E=T_0\log T_0-\sum_i t_i\log t_i$, taking $0\log 0=0$. Let $E_r,E_c$ be the sums of this quantity on rows and columns of $w$, respectively. All positive entries and positive totals are between $\log3$ and $L$, so $x\log x$ is $O(H)$-Lipschitz on these values together with zero. The individual entry terms cancel, giving $E_r\le E_c+O(H\beta)$.

For a nonempty list of positive weights and maximum $M$, its entropy $\sum_i t_i\log(T_0/t_i)$ is at least $T_0\log(T_0/M)\ge T_0-M$. In a column the largest entry contributes at most $T_0-M$ by $\log x\le x-1$. Each other entry contributes at most $O(H)t_i$. Empty lists cost zero, so
$$
 \sum_p(R_p-\max_q w_{pq})\le E_r\ll H(D+\beta).
$$
Apply (9) with just a largest entry deleted in each nonempty row. Summation yields
$$
            S\ll H^4(P+D+\beta)\ll H^5(P+D).
 \tag{11}
$$

The small entries cost at most $HW$ in $D$. Columns with $n_q<Y$ cost at most $HPY$ altogether. Each remaining column has at most one large entry beyond a maximum, costing $O(H^2\sqrt P)$ by Section 3. Consequently
$$
 D\ll HW+HPY+H^2\sqrt P\cdot\#\{q:n_q\ge Y\}.
$$
Substitute (8) and (10) into (11) and use $L\le HS$. Fixed powers of $H$ are absorbed by decreasing the positive constant in the exponential. This proves (1). $\square$

The exponent $\theta$ in Section 4 depends on $P$ because the guaranteed share after deleting two targets can decrease as a power of $H$. A fixed positive $\theta$ would make the factor $3H^{-6\theta}$ tend to zero, losing the comparison with the two possible large suppliers. This is the point where the fixed power saving for incidences fails to transfer directly to total size.

## 6. A conditional fixed power for total size

For this section alone assume that for an absolute $K\ge1$ we have
$$
             p^n\le K\,\operatorname{rad}\big(p(p^n-1)\big)^2
             \qquad(p\text{ prime},\ n\ge2).
 \tag{12}
$$
Here the radical is the product of distinct prime divisors. This is a special case of the constant-multiple form of classical $abc$ at $\varepsilon=1$, applied to the pairwise coprime positive integers $1,p^n-1,p^n$. [Andrew Sutherland's verification report, ClassicalABC](https://math.mit.edu/~drew/abc/) gives the Lean statement and independent check results for the OpenAI release. We have not independently replayed that proof. The bounds in (1) use no such input.

For $n=n_p$ the radical in (12) is at most $p(p-1)e^{b_p}\prod_{q:m_{pq}>0}q$ since $p^{n_p}-1=(p-1)S_p$ and $e^{b_p}$ contains all factors omitted in trimming. Hence
$$
 L\le \sum_p n_p\log p
   \le 2\beta+\sum_p \big(\log K+2\log(p(p-1))\big)
           +2\sum_{p,q:\,m_{pq}>0}\log q
   \ll_K H(P+I).
$$
Since $S\le 2L/\log3$, we get the conditional estimate
$$
                      S+\log N\ll_K H P^{3/2-1/8000}.
$$

This draft has not been formally verified or peer reviewed. No priority claim is intended.

## Reproduction

Run [the check script](source/Energy-source/verify.py) with Python 3.10 or later, without disabling assertions. It checks the exponent margin $101/4000$ in (4)–(5) with exact fractions. For eight prime cutoffs through 389 it tests products on 1,022 pairs of common targets, using all suppliers whose residues lie in the indicated subgroups. It checks 15,743 Fourier moment identities and inequalities by integer residue counts. These finite checks concern the ingredients of Section 2, not the asymptotic assertion or the extra hypothesis (12).
