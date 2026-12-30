# A spacing bound for prime divisibilities in an odd perfect number

**Jacob Sussman** · AI-assisted proof draft for review

Let $N$ be an odd perfect number. Write $P$ for its largest prime divisor, $H=\log P$, $L=\log N$ and $K=\omega(N)$. We impose no restriction on the exponents. Give the prime divisor graph its primitive positive integer weights as in Section 1.

**Theorem 1.** Along any family with $P\to\infty$, if the number of different weight values is $o(H/\log H)$, then

$$
 \max_{p\mid N} v_p(N)\le P^{1/2+o(1)},\qquad
 \sum_{p\mid N} v_p(N)^3\le P^{2+o(1)},\qquad
 L\le K^{2/3}P^{2/3+o(1)}.
$$

In particular $P\ge L^{3/4-o(1)}$. This includes any fixed number of weight values, even if the values themselves vary. Theorem 1 uses a classical lower bound for a linear form in logarithms. It does not assume a conjectural radical estimate.

There is also a fifth moment bound for the numbers of **distinct** outgoing primes, with no hypothesis about the number of weight values. Using integer $abc$ as an explicit additional hypothesis converts that estimate into a bound on exponents. For example, if the number of weight values is $P^{o(1)}$, comparing both ends of a typical arrow gives $P\ge L^{1-o(1)}$ under that hypothesis (Theorem 5).

The mechanism is a comparison of two estimates. Integrating cuts in the graph controls the sum of squared logarithmic errors. In a row at $p$, most of the product comes from orders that divide $v_p(N)+1$ and are large. Two such orders must have a large common divisor. This forces a gap between targets even when their orders differ.

## 1. A sum of squared errors

For $p\mid N$ prime, write $a_p=v_p(N)$, $n_p=a_p+1$ and $S_p=(p^{n_p}-1)/(p-1)$. Let $E$ be the unique prime with odd exponent. Put $M_{pq}=v_q(S_p)$ for primes $p,q\mid N$. By $\sigma(N)=2N$ the column sums are $a_q$, the only omitted prime is 2, and that prime occurs once in the row at $E$. Use the positive integer weights with relatively prime entries satisfying

$$
                  \sum_q M_{pq}w_q=a_pw_p.
$$

See [Integer weights in the prime divisor graph](Weights.md), Section 1, for existence and the cut identity. Set $R_p=(\log p)/w_p$, $g_p=\log(S_p/p^{a_p})$, and on each arrow put

$$
                 \delta_{pq}=\log q-(w_q/w_p)\log p=w_q(R_q-R_p).
$$

Here $\sum_p g_p=\log2$ and the unique maximum $R_{\max}$ is at $E$. For $R_{\min}\le r<R_{\max}$ set $C(r)=\sum_{R_i\le r}g_i$. Away from the finitely many endpoints,

$$
 C(r)=\sum_{p\to q\,:\ r\ \mathrm{between}\ R_p,R_q}
                         M_{pq}w_q |R_q-r|. \tag{1}
$$

This follows by summing the equations $\sum_q M_{pq}w_q(R_q-R_p)=g_p-[p=E]\log2$ over the lower set and using equality of the row and column sums of $(M_{pq}w_q)$. Extend $C$ by zero outside the range. Evaluating at one-sided limits at $R_p$ gives

$$
 \sum_q M_{pq}|\delta_{pq}|\le 2\log2,\qquad
                    |\delta_{pq}|\le\log2 . \tag{2}
$$

Indeed the upward arrows from $p$ are covered by one limit and the downward arrows by the other.

Let $T$ be the number of distinct $w_p$ and define

$$
         B=\min\{T,\ 1+\log(R_{\max}/R_{\min})\}.
$$

**Lemma 2.** The complete matrix satisfies

$$
              \sum_{p,q} M_{pq}\delta_{pq}^2
                     \le 2(\log2)\log(2P)\,B . \tag{3}
$$

To see this, the integral of a single summand in (1) over its full interval equals $M_{pq}\delta_{pq}^2/(2w_q)$. On this interval $w_q r\le\log q+|\delta_{pq}|\le\log(2P)$. For each fixed value $w_q=w$ all the corresponding intervals are therefore in $[0,\log(2P)/w]$. Integrate, bound $C$ by $\log2$, and multiply by $2w$. Summation proves the estimate with $T$. Alternatively integrate $C(r)/r$ over the whole range. On each interval $1/r\ge w_q/\log(2P)$, giving the bound with $\log(R_{\max}/R_{\min})$. $\square$

## 2. Orders and rows with few different target weights

We use $n_p\le P$. Indeed for $n_p\ge3$ the [primitive divisor theorem](https://mathworld.wolfram.com/ZsigmondyTheorem.html) gives a prime of order $n_p$ for the base $p$ since $p$ is odd. This prime is odd, divides $S_p$, and is at least $n_p+1$. The length two case is immediate.

Let $J$ be the largest number of distinct target weights in **one** row. Thus $J\le T$. We prove a local form of Theorem 1. If $J=o(H/\log H)$, then

$$
    \max_p n_p\le P^{1/2+o(1)},\qquad
    \sum_p n_p^3\le B P^{2+o(1)}. \tag{4}
$$

This also allows many distinct weights overall. For instance $B=P^{o(1)}$ if the weight ratio is bounded by a fixed power of $P$, since $R_{\max}/R_{\min}\le (H/\log3)\max w_p/\min w_p$.

**Keeping mass after deletions.** Fix $\epsilon>0$ small. In any row with $n=n_p\ge P^{4\epsilon}$, remove the full prime powers belonging to any set of at most $J$ targets. The remaining odd part of $S_p$ has logarithm at least $nP^{-\epsilon/2}$ for sufficiently large $P$.

To prove this let $q_i^{k_i}$, $1\le i\le l\le J$, be the removed powers. Write $A=(p^n-1)/\prod_i q_i^{k_i}\ge p-1\ge2$. Then

$$
  -n\log p+\sum_i k_i\log q_i+\log A=\log(1-p^{-n})
$$

is nonzero with absolute value at most $2p^{-n}$. We use [Bugeaud, Theorem 1.1, (1.2)](https://arxiv.org/abs/2209.00275), the rational case of the linear form estimate with a constant exponential in the number of terms. The heights are $\max(1,\log x)$ on our positive integers. We have $k_i\le nH/\log3$ and $n\le P$. Thus for an absolute $C>1$,

$$
 n\log p-\log2\le C^{l+2}H^{l+1}\max(1,\log A)\,O(H).
$$

Since $(J+2)\log(CH)=o(H)$, this gives $\log A\ge nP^{-o(1)}$ uniformly. Subtracting $\log(p-1)$ and at most $\log2$ proves the assertion. The argument uses the bound on the number of **removed** targets even when the original row has many more.

**Spacing after the deletions.** For an arrow $p\to q$ write $d_q=\operatorname{ord}_q(p)$, which divides both $n$ and $q-1$. Discard all targets with $d_q<nP^{-\epsilon}$. For each single order $d$ the complete powers $q^{M_{pq}}$ at that order divide $p^d-1$ up to factors from $n$. More precisely,

$$
 M_{pq}\le v_q(p^{d_q}-1)+v_q(n)
$$

by lifting the exponent at the odd prime $q$. The total discarded logarithm is bounded by

$$
   \sum_{\substack{d\mid n\\d<nP^{-\epsilon}}} dH+\log n
   \le nP^{-\epsilon+o(1)}.
$$

Here $\tau(n)=P^{o(1)}$ uniformly for $n\le P$ by the elementary divisor bound. For example, in $\prod_{r^e\parallel n}(e+1)$ use $e+1\le r^{\eta e}$ for all sufficiently large primes $r$, and a fixed power of $1+H$ for the others, for each fixed $\eta>0$.

Any two remaining distinct targets $q,q'$ satisfy

$$
 |q-q'|\ge\gcd(d_q,d_{q'})\ge d_qd_{q'}/n
                             \ge nP^{-2\epsilon}.
$$

For equal target weights the difference of the $\delta$ values is $\log q-\log q'$, of magnitude at least $nP^{-1-2\epsilon}$. Delete also one target of smallest absolute error in each remaining weight class. Every survivor has

$$
                   |\delta_{pq}|\ge \tfrac12 nP^{-1-2\epsilon}.
$$

At most $J$ prime powers were removed in this last step. The mass estimate applies to precisely that choice in the original row. Subtracting also the small orders leaves logarithm at least $\tfrac12 nP^{-\epsilon/2}$. Since each copy has logarithm at most $H$, there are at least $nP^{-\epsilon}$ surviving copies for large $P$.

**Completion of (4).** Equations (2) and (3) now give, for $n_p\ge P^{4\epsilon}$,

$$
    \tfrac12 n_p^2 P^{-1-3\epsilon}\le2\log2,\qquad
    \sum_{p:\ n_p\ge P^{4\epsilon}}\tfrac14 n_p^3 P^{-2-5\epsilon}
                     \le 2(\log2)\log(2P)B .
$$

The other rows contribute at most $P^{1+12\epsilon}$ to the third moment. Take $\epsilon$ arbitrarily small to get (4). Under Theorem 1 we have $B\le T=P^{o(1)}$, and Hölder gives $L\le H K^{2/3}(\sum n_p^3)^{1/3}$. This proves Theorem 1 since $K\le P$. $\square$

## 3. A fifth moment without a restriction on the weights

Let $D_p=\#\{q:M_{pq}>0\}$ count distinct odd targets, regardless of multiplicity. Then

$$
        \sum_p D_p^5\le (KJ^5+P^2 J^2 B)P^{o(1)} . \tag{5}
$$

In particular, since $J\le T$ and $B\le T$, the right hand side can be bounded by $(KT^5+P^2 T^3)P^{o(1)}$.

**Proof.** Fix $\epsilon>0$. It suffices to treat rows with $D=D_p\ge J P^{2\epsilon}$ since the others contribute at most $KJ^5P^{10\epsilon}$. Discard targets of order below $D P^{-\epsilon}$. There are at most $\tau(n_p) D P^{-\epsilon} H/\log3=o(D)$ of them, since every prime of order $d$ divides $p^d-1$.

Group the rest by both weight and order, into at most $J\tau(n_p)$ classes. In each class, distinct primes differ by at least the common order, so the values of $\delta_{pq}$ are separated by at least $D P^{-1-\epsilon}$. For $b\ge2$ real numbers spaced at least $s$ apart the sum of their squares is at least $s^2 b(b^2-1)/12$. Indeed subtracting the mean only decreases the sum, and the resulting sum is $1/b$ times the sum of squared differences over unordered pairs.

Singleton classes account for $o(D)$ targets. By the spacing estimate and Hölder on the other classes, the row sum of $M_{pq}\delta_{pq}^2$ is at least a constant times

$$
        D^2P^{-2-2\epsilon}\frac{D^3}{J^2\tau(n_p)^2}.
$$

Sum over the rows, use (3), and let $\epsilon$ decrease to prove (5). $\square$

**Conditional application.** Assume the integer $abc$ inequality in the form $\log\operatorname{rad}(uvw)\ge(1-\eta)\log w-C_\eta$ for coprime positive $u+v=w$ and every $\eta>0$. Taking $1+(p^{n_p}-1)=p^{n_p}$ and $\eta=1/2$ gives

$$
 D_p H+\log2\ \ge\ \log\operatorname{rad}(S_p)
          \ge (n_p/2-2)\log p-C_{1/2}.
$$

Thus $n_p\ll 1+D_p H$, and (5) holds with $n_p$ in place of $D_p$. Another use of Hölder yields

$$
        L\le \left(KJ+K^{4/5} P^{2/5}J^{2/5} B^{1/5}\right)P^{o(1)} .
$$

If $T=P^{o(1)}$ this is $L\le P^{6/5+o(1)}$, giving $P\ge L^{5/6-o(1)}$ in this case. Sections 4–6 improve this.

## 4. Counting suppliers in a short interval

We can improve the bound on the **sum** of the $D_p$ by also using the order restriction at the supplier end of a short interval.

**Lemma 3.** Let $G$ be a subgroup of order $d$ in the multiplicative group modulo a prime $q\le P$. If $2Z^2<q$ and $Z\ge1$, then an interval of length $Z$ contains at most

$$
            P^{o(1)}(d^{2/3}+Z d^{1/4}q^{-5/16}) \tag{6}
$$

integers from a specified coset of $G$ modulo $q$.

**Very short intervals.** First take an interval of length $T_0\le c q^{1/8}$ for a sufficiently small absolute $c$. Then the count is at most $d^{1/3}P^{o(1)}$. Intervals of length below one are immediate. Write the integers as $u+x$ with $1\le x\le 2T_0$. Group ordered triples by their product modulo $q$. There are at most $d$ classes. In each nonempty class fix one reference triple. Subtract its monic product polynomial $\prod_i(X+x_i)$ from each triple's corresponding polynomial. The differences have degree at most two, coefficients $O(T_0),O(T_0^2),O(T_0^3)$ in descending order, and vanish at $u\bmod q$.

If all differences vanish identically there are only permutations. Otherwise choose a primitive irreducible factor $F_0$ over the integers of a nonzero difference, vanishing at $u\bmod q$. Such a factor exists for large $q$, since the content is smaller than $q$. Every difference is divisible by $F_0$ over the rationals. Indeed the resultant with $F_0$ is divisible by $q$. For a quadratic $F_0$ and quadratic difference it is $O(T_0^8)$ by the quadratic resultant formula. For a linear factor $aX+b$, $|a|\ll T_0^2$, $|b|\ll T_0^3$ by factoring the leading and constant terms, or by removing a zero root first. Its resultant with a quadratic is $O(T_0^7)$. The same bounds suffice for lower degrees. With $c$ sufficiently small these resultants must be zero.

Thus at a complex root of $F_0$ all triple products agree. Taking the product over its conjugates and including the leading coefficients gives a fixed integer $\prod_i F_0(-x_i)$, up to common sign. It is nonzero since a root $-x_i$ would force $F_0$ to be linear and $u+x_i$ zero modulo $q$. Its size is bounded by a fixed power of $P$. The divisor bound gives at most $P^{o(1)}$ factorizations into three signed integers, and each factor gives at most two possible indices. This proves the very short interval assertion.

**Rational representatives.** The number of residues in $G$ represented by reduced fractions of height at most $A\le P$, with nonzero denominator modulo $q$, is at most

$$
                P^{o(1)}\sqrt d\,(1+A^2/\sqrt q), \tag{7}
$$

where height here means the maximum absolute numerator or denominator. Choose one representative per residue with positive denominator. Independently assign each prime up to $A$ to numerator or denominator with equal probability. Keep only fractions whose prime factors respect the assignments. Each has probability at least $P^{-o(1)}$ of being kept since $2^{\omega(n)}\le\tau(n)$ for the absolute product of numerator and denominator. Fix an assignment keeping at least this fraction of the list.

Products of two retained fractions have no cancellation and each product has at most $P^{o(1)}$ representations by the divisor bound. They occupy at most $d$ residues. Within any residue, distinct reduced fractions of height at most $A^2$ have determinant of magnitude at least $q$. Their vectors lie in a half-plane with lengths at most $\sqrt2 A^2$, so their directions differ by at least $q/(2A^4)$ radians. There are at most $O(1+A^4/q)$ per residue. Taking square roots gives (7).

**Combining the estimates.** Suppose there are $b$ integers in the original interval in the given coset. Let $b_h$ count ordered pairs of them having ratio $h\in G$. When $b_h\ge2$, the differences of all such pairs are collinear. Their determinants are divisible by $q$ and bounded by $2Z^2<q$. Thus the pairs lie on an integer line with primitive step of height $A\le Z$ representing $h$ as a fraction modulo $q$. Both coordinates of the step are nonzero since the interval length is less than $q$. In particular $b_h\ll Z/A$.

In $b^2=\sum_h b_h$ the terms $b_h=1$ cost at most $d$. The ratios with $A\le q^{1/4}$ cost at most $b\sqrt d\,P^{o(1)}$ by (7). For $A\ge C Z/q^{1/8}$, with $C$ sufficiently large, use the coordinate of larger step. Dividing that coordinate by the step modulo $q$ shows that the integer line parameter belongs to a translate of a coset in an interval of length at most $Z/A$. Translating the interval and applying the very short estimate gives a total at most $d^{4/3}P^{o(1)}$. For the intervening dyadic ranges $A\asymp A_0$ use (7) times $O(Z/A_0)$, obtaining at most

$$
   P^{o(1)}\sqrt d\, Z A_0/\sqrt q
          \ll P^{o(1)}\sqrt d\, Z^2 q^{-5/8}
$$

per range. Overlap of the first two ranges is harmless. Solving the resulting quadratic inequality for $b$ proves (6). $\square$

## 5. A stronger first moment

**Theorem 4.** For every odd perfect number as above,

$$
                   \sum_p D_p\le T P^{7/6+o(1)} .
$$

Under the integer $abc$ hypothesis of Section 3 this gives $L\le T P^{7/6+o(1)}$ and, for $T=P^{o(1)}$, $P\ge L^{6/7-o(1)}$.

**Proof.** Take $\rho=P^{-7/12}$. By (3) the number of arrows with $|\delta_{pq}|>\rho$ is at most $T P^{7/6+o(1)}$. On the remaining arrows, for a given supplier and target weight, the targets lie in an interval of length $O(P\rho)$ since their logarithms differ by at most $2\rho$. For a fixed order $d\mid n_p$ with $d\ge P^{1/4}$ they are 1 modulo $d$. This costs $O(1+P\rho/d)=O(P^{1/6})$ per supplier, weight and order, giving the desired bound for these arrows.

For smaller orders fix the target $q$, the supplier weight and $d\mid q-1$. The supplier logarithms now differ by at most $2(w_p/w_q)\rho=O(H\rho)$, since $(w_q/w_p)\log p\ge\log q-\rho$. Thus the supplier interval has length at most $Z=C H P^{5/12}$ for an absolute $C$. The residues are in the order-$d$ subgroup. Summing the elementary estimate $d(1+Z/q)$ for $q\le2Z^2$, with the divisor bound for the possible orders, costs at most $T P^{13/12+o(1)}$. For larger $q$ use (6). The first term costs $T P^{1+1/6+o(1)}$. The second costs at most

$$
       T P^{5/12+1/16+o(1)}\sum_{q\le P}q^{-5/16}
                   \le T P^{7/6+o(1)} .
$$

The conditional assertion follows from $n_p\ll 1+D_p H$ under the stated inequality. $\square$

## 6. Comparing the two ends of an arrow

**Theorem 5.** Assuming the integer $abc$ inequality stated in Section 3, we have

$$
                           L\le P^{1+o(1)} T^4 .
$$

In particular $P\ge L^{1-o(1)}$ if $T=P^{o(1)}$. Here the variation in the logarithms of both endpoints matters. The conclusion is stronger than Theorem 4 for small $T$, while the distinct-pair estimate of Theorem 4 is independent of the radical hypothesis.

We prove a more local version. Group the targets $q$ in bands $2^j\le w_q<2^{j+1}$. For each occupied band let $U_j$ be the **maximum**, over targets in that band, of the number of distinct weights among the suppliers to that individual target. Write $U=(\sum_j U_j^2)^{1/2}$. Then

$$
                           L\le P^{1+o(1)} U^4 .
$$

Indeed $U\le\sum_j U_j\ll T\log(2H)$ by (2), since the weight at either end of an arrow is within a factor $O(H)$ of the other. A fixed supplier weight therefore figures in only $O(\log(2H))$ target bands. To see the potential improvement, if $\max w_p/\min w_p$ is bounded by a fixed power of $P$ and each prime has suppliers of only $P^{o(1)}$ different weights, the local version gives $P\ge L^{1-o(1)}$ even without bounding $T$.

**An auxiliary interval estimate.** In the setting of Lemma 3 the count is also at most $d^{3/4}P^{o(1)}$. To see this, replace triples by pairs in the very short interval proof. With length $T_0\le c q^{1/3}$ the polynomial differences are linear, with coefficients $O(T_0),O(T_0^2)$. Their pairwise resultants are $O(T_0^3)$, so the same argument gives at most $d^{1/2}P^{o(1)}$ points. In the ratio argument the small step heights up to $q^{1/4}$ still cost at most $b\sqrt d P^{o(1)}$. All larger steps give parameter intervals of length less than $q^{1/4}$, so their combined cost is at most $d^{3/2}P^{o(1)}$. This implies the assertion. Bounded primes are absorbed in the constants.

**The distribution on arrows.** Suppose instead that on a sequence with $P\to\infty$,

$$
 \beta=\log_P L-1>4\gamma+100\epsilon,\qquad
 \gamma=\log_P U,\qquad \gamma_j=\log_P U_j,
$$

for a fixed sufficiently small $\epsilon>0$. The quantities $\beta,\gamma$ may vary. Give the arrow $p\to q$ probability $M_{pq}\log q/L$. Its target law is $a_q\log q/L$. Its source law differs from this same law by $O(1/L)$ in total variation, by the row sums
$\sum_q M_{pq}\log q=a_p\log p+g_p-[p=E]\log2$.

For such an arrow put

$$
 r=\log_P p,\qquad s=\log_P q,\qquad
 h=\log_P n_p,\qquad h'=\log_P n_q,\qquad
 x=1+\beta-r,\qquad y=1+\beta-s .
$$

In particular $x,y\ge\beta$, and all the coordinates are bounded since $L\le P^2 H$. We will prove a strict decrease of $h-x/4$ on a set of arrows of probability tending to one. The approximate equality of the two endpoint laws precludes such a decrease by a fixed amount.

**Removing exceptional arrows.** Each of the next restrictions discards a set of probability $o(1)$.

* Require $h\ge x-\epsilon$ and $h'\ge y-\epsilon$. For example the target weight of vertices violating this is bounded by $H P^{-\epsilon}\sum_{q\le P}1/q=o(1)$ even summing over all integers in the harmonic sum. Use the two endpoint laws for sources.
* Require $M_{pq}=1$. Indeed the sum of $(M_{pq}-1)_+\log q$ is at most $\sum_p\log(S_p/\operatorname{rad}(S_p))$. Using $1+(p^{n_p}-1)=p^{n_p}$ in $abc$ bounds the latter by $\sum_p(2\log p+\eta n_p\log p+C_\eta)$. Divided by $L$, the upper limit is at most $\eta$ for every fixed $\eta>0$ by $L>P^{1+100\epsilon}$. An entry of multiplicity at least two has total mass at most twice its excess mass.
* Require $s>1/2+\epsilon$. In fact $n_p\le P^{1/2+o(1)}$ uniformly here. To see this, use $n_p\ll1+D_p H$ from Section 3. For fixed $\xi>0$ there are at most $n_pP^{-\xi+o(1)}$ targets of order less than $n_pP^{-\xi}$ by the small-order estimate. Every other order $d\mid n_p$ gives at most $P/d\le P^{1+\xi}/n_p$ targets since they are 1 modulo $d$. The divisor bound and then $\xi\to0$ give the asserted estimate. Now $h'\ge y-\epsilon$ implies $s\ge 1/2+\beta-\epsilon-o(1)$.
* For a target in band $j$ put $\tau_j=(1+\beta)/2-\gamma+\gamma_j-\epsilon$. Require $|\delta_{pq}|\le P^{-\tau_j}$. The proof of (3) gives $\sum_{p,q:\ q\text{ in band }j}M_{pq}\delta_{pq}^2=O(H)$ by integrating over $[0,2^{-j}\log(2P)]$ and using $w_q<2^{j+1}$. Thus the discarded probability summed over all bands is at most

$$
 \frac{O(H^2)}{L}\sum_j P^{2\tau_j}
      =O(H^2)P^{-2\epsilon}\sum_j U_j^2/U^2=o(1).
$$

In particular $\tau_j>1/2+\epsilon$ for each occupied band.

**Counting suppliers.** Fix $q$ in band $j$, a supplier weight and an order $d\mid q-1$. The remaining suppliers in this class have logarithmic width $O(H P^{-\tau_j})$, since $w_p/w_q=O(H)$ as in Theorem 4. They lie in an interval of length $P^{r-\tau_j+o(1)}$ with $r$ taken at any occupied point in it. The interval is shorter than $q$ since $r\le1$ and $s>1/2+\epsilon$. Thus there are at most $d$ suppliers in this class. Splitting the interval into pieces of length at most $\sqrt q/3$ gives another upper bound by the auxiliary estimate. The two bounds together are

$$
       d,\qquad d^{3/4}P^{(r-\tau_j-s/2)_++o(1)} .
$$

Also $d\le n_p=P^h$ on every arrow. Outside probability $o(1)$, we conclude

$$
  h'\le h+\gamma_j+\epsilon,\qquad
  h'\le \tfrac34 h+\gamma_j+(r-\tau_j-s/2)_++\epsilon. \tag{8}
$$

Indeed if an arrow violates either inequality, the corresponding count for its entire class is at most $P^{h'-\gamma_j-\epsilon+o(1)}$. The number of classes at $q$ is at most $U_j\tau_0(q-1)$, where $\tau_0$ denotes the divisor count. Thus the violating simple arrows take at most $P^{-\epsilon+o(1)}$ of each target's mass since $a_q=n_q-1\ge n_q/2$. This argument does not require equal supplier lengths within a class.

**The strict decrease.** Put $\Delta=(h'-y/4)-(h-x/4)$. If $r-\tau_j-s/2\le0$, the second inequality in (8) gives

$$
 \Delta\le\gamma+\epsilon+(x-h)/4-y/4
           \le\gamma+5\epsilon/4-\beta/4<-\epsilon .
$$

Otherwise take the average of the two upper bounds in (8). Since $r-\tau_j-s/2=y/2-x+\gamma-\gamma_j+\epsilon$ and $\gamma_j\le\gamma$, this gives

$$
 \Delta\le \gamma+3\epsilon/2-h/8-x/4
         \le \gamma+13\epsilon/8-3\beta/8<-\epsilon .
$$

The bounded difference $\Delta$ therefore has expectation at most $-\epsilon+o(1)$, contradicting the endpoint laws. This proves Theorem 5. $\square$

## Scope

The cut and spacing arguments apply to any odd perfect number. The improvement to a power bound for $L$ depends on how many different weights the graph uses. The integer weights can in principle vary widely. No uniform bound on their number, no finiteness for unrestricted exponents, and no nonexistence result are claimed. The draft has not been peer reviewed or formally verified.
