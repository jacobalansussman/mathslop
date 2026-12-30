# A size bound from the rank left after removing one target per row

**Jacob Sussman** · AI-assisted proof draft for review

Let $N$ be odd perfect. Write $P$ for its largest prime factor, $H=\log(2P)$, $k=\omega(N)$, $a_p=v_p(N)$, $n_p=a_p+1$, and $S=\sum_{p\mid N} n_p$. Thus $S=\Omega(N)+k$. For $p,q$ prime divisors of $N$ let
$$
             m_{pq}=v_q\big(\sigma(p^{a_p})\big).
$$
In each row set **at most one entry** equal to zero, removing all copies at the chosen position. Write $B$ for the resulting matrix and $r$ for its rational rank.

**Theorem (unconditional).** For $\theta=1/500$ and an absolute constant $C$,
$$
 \boxed{\displaystyle
 S+\log N\ll k\left(\frac{P(r+1)}k\right)^{1-\theta}H^C .}         \tag{1}
$$
One can also use the rank on ordinary rows alone, at the cost of a constant factor, since omitting the single odd-exponent row changes rank by at most one. In particular, along any sequence with $\log N\ge P^{1+\gamma}$ for fixed $\gamma>0$,
$$
                r+1\ge P^{\gamma/(1-\theta)-o(1)} .
$$
Indeed $k\le P$. This is a restriction on families with large total exponent or log size relative to $P$. The bound can say little when $P$ itself is large.

[Residual](Residual.md) gives unbounded triangular size without a size regime under the logarithmic frame hypothesis. Here we give a quantitative estimate for rational rank using the original positive entries. We use the entropy calculation of [Height](Height.md) and extend the product-set estimate of [Energy](Energy.md) to suppliers and targets with different size bounds. Neither $abc$ nor the frame hypothesis is used.

## 1. Retaining a substantial sum of entries

All implicit constants are absolute. Write $X\lesssim Y$ for $X\ll H^C Y$ with an absolute $C$ that may change. We can suppose $P$ sufficiently large. Put $D=\sum_q(a_q-\max_p m_{pq})$. We show
$$
                  S\lesssim k+T,\qquad
            T=\sum_{p,q:\ B_{pq}\le P^{13/20}} B_{pq}.            \tag{2}
$$
There is no size restriction on the entries allowed to be erased.

For an occupied cell $p\ne q$ put $d=\operatorname{ord}_q(p)$. Then $d\mid n_p$, $d\mid q-1$ and
$$
            m_{pq}\le v_q(p^d-1)+v_q(n_p).                       \tag{3}
$$
This follows by lifting the exponent, including $d=1$. As $\sum_p m_{pq}=a_q$, summing (3) with weight $\log q$ gives $\log N\le k^2 P H+\sum_p\log n_p$. Since $\log n\le(n-1)\log3/2+O(1)$, $\log N\ll k^2 P H$ and $\log n_p\ll H$ uniformly. This also allows bounded $P$ to be absorbed in (1).

We give details of the logarithmic-form and entropy steps. In any row pick one positive entry, of value $m$ in column $q$, and write
$$
 A=(p^{n_p}-1)/q^m\ge p-1,\qquad
 \Lambda=-n_p\log p+m\log q+\log A=\log(1-p^{-n_p}).
$$
Here $A\ge2$ is an integer and $\Lambda$ is nonzero. Apply [Bugeaud, Theorem 1.1, (1.2)](https://arxiv.org/pdf/2209.00275#page=2), with three positive rational arguments, field degree one and last coefficient one. All coefficients have log size $O(H)$, so
$$
 n_p\log p-\log2\le-\log|\Lambda|\ll H^2\log p\log A .
$$
As $A$ contains $p-1$, at most one factor 2 besides that in $p-1$, and the rest of the row, this gives
$$
               n_p\ll H^3\left(1+\sum_{j\ne q}m_{pj}\right).   \tag{4}
$$
For no choice, the same bound with the whole row follows directly from $\sigma(p^{a_p})>p^{a_p}$ and the total factor 2.

For a nonnegative vector $w$ of sum $s$ use $E(w)=s\log s-\sum_i w_i\log w_i$, with $0\log0=0$. Summing first by rows and then by columns of $m_{pq}\log q$, the entry terms cancel in the difference. Row and column totals at the same prime differ in absolute value by a total over the primes of at most $2\log2$, since the increments $\log(\sigma(p^{a_p})/p^{a_p})$ sum to $\log2$ and a single $\log2$ is removed. All nonzero totals are between $\log3$ and $\log N$. Thus the two entropy sums differ by $O(H)$.

In a column choose an entry $w_i=M$ of largest weight. Its term in $E(w)=\sum_i w_i\log(s/w_i)$ contributes at most $s-M$ by $\log t\le t-1$. All other terms cost $O(H)$ per unit of weight. The column entropy sum is therefore $O(H^2D)$. For each row the entropy dominates $\log2$ times the weight outside a largest entry since each other entry is at most half the sum. Taking (4) at a largest weight in every row proves $S\lesssim k+D$.

Every column after setting aside one maximum has remaining entries $O(H\sqrt P)$. Indeed two distinct bases with $m_{pq}>C H\sqrt q$ would both satisfy $p^{q-1}\equiv1\bmod q^\ell$ with $\ell\log q>2\lfloor\sqrt q\rfloor H$, by (3) and $\log n_p\ll H$ for large enough $C$. Take each of the two bases to all powers from zero to $\lfloor\sqrt q\rfloor$. Their pairwise products are distinct integers smaller than $q^\ell$, all roots of $t^{q-1}=1$ modulo $q^\ell$. There are more than $q$ of them, impossible by simple lifting from the $q-1$ roots modulo $q$.

Rows with $n_p>P^{3/5}$ number at most $S/P^{3/5}$. Each erased entry counted in $D$ in such rows costs $O(H\sqrt P)$, so their total contribution from erasures is $O(HS P^{-1/10})$. In the remaining rows all entries are at most $P^{13/20}$ for large $P$, by $m_{pq}\log q\le n_pH$. An erased entry there is at most $n_pH/\log3$, so its cost is bounded via (4) by $O(H^4)$ times one plus the retained row sum. All unerased entries counted in $D$ are already included in $T$. Substituting these estimates in $S\lesssim k+D$ and absorbing the term with $P^{-1/10}$ proves (2).

## 2. Estimating rank from a subset of cells

For the full matrix $B$ denote the row sums by $R_p$ and column sums by $C_q$. The matrix with entries $B_{pq}/\sqrt{R_p C_q}$, using zero for empty rows or columns, has operator norm at most one. Indeed weighted Cauchy–Schwarz bounds the squared output on a vector $z$ by $\sum_{p,q} B_{pq}|z_q|^2/C_q\le\|z\|_2^2$. Its rank is $r$, since row and column rescalings are invertible on the nonzero parts and real rank equals rational rank here. Hence
$$
               r\ \ge\ \sum_{B_{pq}>0}\frac{B_{pq}^2}{R_p C_q} .       \tag{5}
$$

Suppose a subset of cells with $M\le B_{pq}<2M$ has mass at least $\lambda S$, with at most $\alpha$ selected cells per row and $\beta$ per column. The sum of all entries of $B$ is at most $S$. For the selected set $I$ apply Hölder, using (5) for the full matrix. We obtain
$$
 (\lambda S)^3\le\left(\sum_I B_{pq}\right)^3
 \le \left(\sum_I\frac{B_{pq}^3}{R_p C_q}\right)
         \left(\sum_I R_p\right)\left(\sum_I C_q\right)
 \le 2M r\alpha\beta S^2 .
$$
Thus
$$
                  S\le2\lambda^{-3}r M\alpha\beta.             \tag{6}
$$
We use this when $\lambda^{-1}\lesssim1$. Importantly, no rank bound is being assumed for a matrix obtained by zeroing cells outside the selected subset.

## 3. A common-order estimate on two different scales

Put $\eta=1/400$ and $\nu=1/490$. Take real $P\ge Q$ with $Q$ sufficiently large, and fix an integer $d$ with
$$
             Q^{1/2-\eta}\le d\le Q^{1/2+\eta}.
$$
Let $U$ count primes $p\le P$ each having at least $T_0$ prime targets $Q/2<q\le Q$ for which $\operatorname{ord}_q(p)=d$. Write $Z=Q/d$. We claim, uniformly even for $P$ much larger than $Q$, that
$$
 T_0\ge Z Q^{-\nu}\quad\Longrightarrow\quad UT_0<P Q^{-\nu}.
$$

Suppose otherwise. All targets are $1\bmod d$, giving at most $Z$ targets. Count triples consisting of a base and two distinct targets incident to it. Since $T_0\to\infty$, a common pair $q_1,q_2$ has a set $A$ of incident bases among the $U$ with
$$
 |A|\gg U (T_0/Z)^2\ge (P/Z)Q^{-2\nu}.                         \tag{7}
$$
Write $r_q$ for the number of neighbors of $q$ in $A$, so $\sum r_q\ge |A|T_0$.

For a finite set $V$ write $E_+(V)$ for its additive energy, counting ordered quadruples with first two elements summing to the same value as the last two. Let $B_0=\{p p':p,p'\in A\}$ with duplicates removed. For each target $q$ the subgroup $G_q$ of order $d$ in $\mathbb F_q^\times$ satisfies
$$
 E_+(G_q)\le d^{5/2}Q^{-99/4000+o(1)} .
$$
Indeed [Murphy, Rudnev, Shkredov and Shteinikov, Theorems 1.4 and 6.5](https://www.numdam.org/item/10.5802/jtnb.1095.pdf) give, up to log factors, $d^{49/20}$ for $d\le\sqrt q$ and the maximum of $(d^{104}/q^3)^{1/40}$ and $(d^{68}/q^5)^{1/24}$ for $\sqrt q\le d\le q^{2/3}$. Here $Q/2<q\le Q$ and $d\le Q^{1/2+\eta}<q^{2/3}$. Writing $v=\log_Q d$, twice the saving in the exponent of $Q$ relative to $d^{5/2}$ is at least
$$
 \min\{v/10,\ 3/20-v/5,\ 5/12-2v/3\}\ge 99/2000
$$
before log losses.

Each product reduces into $G_{q_1}\times G_{q_2}$ and has at most $1+P^2/(q_1q_2)\ll P^2/Q^2$ possible lifts in $[1,P^2]$ for its residue pair. In a quadruple satisfying integer equality only three lifts are free, as the fourth integer is then determined. Consequently
$$
 E_+(B_0)\ll(P^2/Q^2)^3 E_+(G_{q_1}) E_+(G_{q_2})
        \le P^6 d^5 Q^{-6-99/2000+o(1)} .                          \tag{8}
$$

For the opposite estimate let $f(t)=\sum_{b\in B_0}e^{2\pi i b t}$. At each target at least $r_q^2/2$ distinct products reduce into $G_q$ by unique factorization. Orthogonality and Cauchy–Schwarz on the residue counts give
$$
 \sum_{j=1}^{q-1}|f(j/q)|^2
     \ge q r_q^4/(4d)-|B_0|^2.
$$
Sum over targets and use $\sum r_q^4\ge (|A|T_0)^4/Z^3$. The total of these second moments is at least
$$
 \frac{Z}{8}\frac{|A|^4T_0^4}{Z^3}-Z|A|^4
       \gg |A|^4 Z^2 Q^{-4\nu},
$$
since $Z Q^{-4\nu}\to\infty$. There are at most $QZ$ fractions, so Cauchy–Schwarz and (7) give
$$
 \sum_q\sum_{j=1}^{q-1}|f(j/q)|^4
       \gg |A|^8 Z^3 Q^{-1-8\nu}
       \gg P^8 d^5 Q^{-6-24\nu}.
$$

The fractions are separated by at least $Q^{-2}\ge P^{-2}$ on the circle. On disjoint intervals of length $P^{-2}$ centered there, bound each center value of $|F|^2$ by the interval average plus the integral of $2|F F'|$ on the interval, with $F=f^2$. The sum is at most $P^2\|F\|_2^2+2\|F\|_2\|F'\|_2\ll P^2E_+(B_0)$ by Parseval and degree at most $2P^2$. This contradicts (8) since $24\nu<99/2000$. This proves the common-order estimate.

## 4. Counting cells by prime, order and multiplicity

Write $x=P(r+1)/k$, so $1\le x\le 2P$ and $kx=P(r+1)$. If $S\lesssim k$ we are done. Otherwise, by (2) and dyadic subdivision we can work with a set of entries of mass at least $\lambda S$, where $\lambda^{-1}\lesssim1$, satisfying
$$
 Q/2<q\le Q,\quad D_0\le d<2D_0,\quad M\le B_{pq}<2M,\quad
 Q\le P,\quad M\le P^{13/20}.
$$
Indeed there are $O(H^3)$ boxes and either $T\ge S/(C H^C)$ for a sufficiently large absolute $C$ or (2) already gives the desired estimate. Start the $q$ intervals at $Q=P$ and halve successively.

For each row and fixed order $d\mid n_p$ there are at most $Q/d$ possible targets by the progression $1\bmod d$. By (3) the sum of $m_{pq}\log q$ over targets of this order is at most $dH+\log n_p\ll dH$. For a fixed column there are at most $\tau(q-1)$ orders and at most $d(1+2P/Q)$ bases for each order. Thus row and column degrees in the box satisfy
$$
 \alpha_p\ll\tau(n_p)\min(Q/D_0,D_0H/M),\qquad
 \beta_q\ll\tau(q-1) D_0P/Q.                                   \tag{9}
$$
We will use $\tau(n)\ll_\epsilon n^\epsilon$ for any fixed $\epsilon>0$. This follows by bounding $b+1$ by $\ell^{b\epsilon}$ for primes $\ell\ge2^{1/\epsilon}$ and paying a fixed constant per smaller prime.

**Large multiplicities.** Suppose $M>H^3$. The column degree is $O(H)$. Otherwise take $\lceil\log_2 q\rceil$ such bases. By (3) their $(q-1)$st powers are all 1 modulo $q^\ell$ with $\ell=\lfloor H^3/2\rfloor$, since $v_q(n_p)=O(H)$. All subset products are distinct integers at most $P^{\lceil\log_2 q\rceil}<q^\ell$ for large $P$, giving more than $q-1$ roots. By (9),
$$
             M\alpha\ll P^{o(1)}(QMH)^{1/2}\le P^{33/40+o(1)}
$$
for the maximum row degree $\alpha$, since $n_p\le P^{O(1)}$. Equation (6) gives $S\lesssim r P^{9/10}\lesssim kx^{1-\theta}$ using $x\le2P$.

**Small multiplicities.** Let $M\le H^3$ and $\epsilon=1/100000$, keeping $\eta$ and $\nu$ from Section 3. We may assume $Q>H^{C_0}$ for a sufficiently large absolute $C_0$. Otherwise there are at most $kQ$ cells and $S\lesssim k$. Discard rows with $n_p> Q^{1/2+\eta}$. Their box mass is at most
$$
 \ll H^4 \sum_{n_p>Q^{1/2+\eta}}\sqrt Q\, n_p^{\epsilon}
 \ll H^4 Q^{-\eta/2} S
$$
using (9). Taking $C_0$ large relative to the fixed log loss in $\lambda$ makes this smaller than $\lambda S/2$ for large $P$. We can now use
$$
           \tau(n_p),\ \tau(q-1)\ll Q^{\epsilon},\qquad
                          d\le Q^{1/2+\eta}.                   \tag{10}
$$
If $Q\le x$, (9) and (10) bound the mass by $\ll k H^4 Q^{1/2+\epsilon}$, sufficient. Assume $Q>x$.

If $D_0<Q^{1/2-\eta}$, then $\alpha\beta\ll HP Q^{-2\eta+2\epsilon}$ by (9)–(10). Otherwise all remaining orders meet the hypotheses in Section 3. Subdivide by the number of retained targets for each fixed pair $(p,d)$, using intervals $T_0\le \#<2T_0$. Choose a part retaining at least $\lambda S/O(H)$ of mass.

At any given column, for each exact order in that part there are $O(P Q^{-\nu}/T_0)$ bases. This follows from Section 3 when $T_0\ge (Q/d)Q^{-\nu}$. Below this threshold the elementary bound $O(dP/Q)$ at the specified column suffices. By (10) the selected part thus satisfies
$$
 \alpha\ll T_0 Q^\epsilon,\qquad
 \beta\ll (P/T_0) Q^{-\nu+\epsilon}.
$$
Here $\nu-2\epsilon>1/500$ and $2\eta>\nu$.

In all cases with $Q>x$ the subset in use satisfies $M\alpha\beta\lesssim P Q^{-\theta}$. By (6),
$$
                    S\lesssim rP Q^{-\theta}\le k x^{1-\theta}.
$$
Since $\log N\le H S$, this proves (1). $\square$

## 5. Checks and limitations

The [checker](source/WeightedRank-source/verify.py) tests the normalized matrix inequality over the rationals, the Hölder estimate and the numerical exponent margins. The finite suite covers 19,786 matrices and 38,807 nonempty boxes. Equality in (5) occurs 965 times, counting the zero matrix. Run with Python 3 using `python3 -B verify.py`. Its example matrices are not assumed to come from perfect numbers. This draft is neither formally verified nor peer reviewed.

The power saving in (1) is small. The argument allows a very large $P$ as well as high rank. In particular it gives no contradiction for arbitrary odd perfect numbers.
