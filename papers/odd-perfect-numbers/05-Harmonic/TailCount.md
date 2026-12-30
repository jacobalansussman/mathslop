# How many large prime divisors does low rank force?

**Jacob Sussman** · AI-assisted proof draft for review

For a hypothetical odd perfect number $N$, put $k=\omega(N)$, $a_p=v_p(N)$ and $n_p=a_p+1$. There is a unique odd exponent by $v_2(\sigma(N))=1$. For every other prime $p$, called ordinary, write
$$
      S_{a_p}(p)=R_p y_p^{m_p},\qquad S_a(X)=1+X+\cdots+X^a .
$$
Here one may designate any prime factor $y_p$ of the divisor sum, taking its full multiplicity $m_p$, or designate nothing and put $R_p=S_{a_p}(p)$. Designated targets divide $N$. Write $r$ for the rational rank of $(v_q(R_p))$ with ordinary rows and all primes dividing $N$ as columns.

**Theorem.** For $k$ sufficiently large put
$$
 H=\log(2k),\qquad J=\log H,\qquad F=\frac{\sqrt J}{\log J}.
$$
There is an absolute $c>0$ such that if $r\le c H/J$, then uniformly for $1\le f\le F$,
$$
 \boxed{\#\{p\mid N:\ p>k^f\}\ \ge\
                \frac{(1-o(1))\,k}{1+2\lceil4f/3\rceil}.}       \tag{1}
$$
For example, taking $f=2$ forces at least $(1/7-o(1))k$ primes above $k^2$. At $f=F$ the threshold grows faster than any fixed power of $k$, with a lower bound of order $k/F$ on the number of primes above it.

[OddArrows](OddArrows.md) bounds $k$ in terms of the single largest prime. [Definable](Definable.md) allows large exponents as an alternative to many large labels. We remove that alternative at the rank scale in (1). There is no upper cutoff on any exponent or on the largest prime. All logarithms are natural.

## 1. Cancelling repeated targets of arbitrary size

Put $X=k^f$. Take $r\le H/J$ for now. Write $U=H^{O(1+r)}$ for an upper bound whose absolute constants may increase at each occurrence. Only a fixed number of products of such bounds will be taken. In particular $\log U=O(H)$. We restrict attention to ordinary starts $p\le X$, so $\log p\le H^2$.

**Claim.** Take any subfamily with $\log n_p\le L$ and a real threshold $Z\ge H^2$. If every row in it satisfies
$$
                      n_p>Z^{A_0(r+1)}(L+H)                      \tag{2}
$$
for a sufficiently large absolute $A_0$, then after discarding at most $r$ rows all have distinct designated targets with $\log y_p>Z$.

Write $B_p$ for the row of $R_p$ valuations. For a row with no target or $\log y_p\le Z$ keep $B_p$ as a vector. Group the other rows by target. For each such group choose a representative $z$, omit its vector, and use
$$
                       m_z B_p-m_p B_z
$$
for each other group member $p$. These vectors still have rank at most $r$. If there are more than $r$ vectors, take a minimal dependence involving at most $r+1$. Its coefficients are signed minors. Their log sizes are $O((r+1)(L+H))$, since all original multiplicities are at most $n_p\log X/\log 2$.

Expanding gives a nonzero dependence $\sum c_pB_p=0$ on at most $2(r+1)$ original rows, with the same log size bound up to a constant. It is nonzero because each selected vector contains its own unique original row, including the ungrouped ones. For each target above the threshold $\sum_{p:y_p=y}c_pm_p=0$. Apply the argument of [OddArrows, Section 2](OddArrows.md#2-large-exponents-force-independent-rows) to
$$
             \Lambda=\sum c_p\log(1-p^{-n_p}).
$$
It is nonzero by disjoint denominator supports after separating the signs. On expanding each term using the divisor sum, all $\log R_p$ contributions cancel in total, as do all designated terms with $\log y>Z$. The remaining positive rational arguments are $p,p-1$ and any smaller designated targets. There are at most $6(r+1)$ terms of logarithmic height at most $Z$, with coefficient log sizes $O((r+1)(L+H))$. Thus [Bugeaud, Theorem 1.1 (1.2)](https://arxiv.org/pdf/2209.00275#page=2) over $\mathbb Q$ gives $-\log|\Lambda|\le Z^{O(r+1)}(L+H)$. On the other hand each $\log(1-p^{-n_p})$ has modulus at most $2\cdot3^{-n_p}$. It follows that the minimum $n_p$ in the relation is at most $Z^{O(r+1)}(L+H)$, contradicting (2). Thus at most $r$ vectors were kept. Discard their corresponding starts to leave just the representatives.

**Two large ranges.** Fix large absolute constants $A$ and then $B$ and put
$$
             W=H^{A(r+1)},\qquad V=k H^{B(r+1)^2}.
$$
Apply the claim separately as follows.

* For $n_p>V$, take $Z=2H^2 W$ and $L=O(k)$ by [Nielsen, Corollary 1.8](https://mathdept.byu.edu/~pace/BestBound_web.pdf#page=8), using just $N<2^{4^k}$. Taking $B$ sufficiently large in terms of $A,A_0$ ensures (2).
* For $W<n_p\le V$, take $Z=H^2$ and $L=\log V\le H^3$ for large $k$. Taking $A>2A_0+6$ ensures (2).

Thus except for at most $2r$ starts, each range points injectively outside $[2,X]$. The top range points beyond every possible target of a row with $n_p\le W$, since such targets have logarithm at most $H^2 W$.

### Shorter lengths

Now take $n_p\le W$. There are at most $U$ possible residuals $R_p$ after at most $U$ further discards. Choose a basis of at most $r$ columns on these rows. At a used basis column $q$ we have $\log q\le n_p\log X\le U$. If $v_q(R_p)>H^4$, lifting the exponent gives
$$
               p^{q-1}\equiv1\bmod q^\ell,\qquad
                         \ell=\lfloor H^4/2\rfloor,
$$
since $v_q(n_p)=O(H)$. There are fewer than $j=\lceil\log_2 q\rceil$ such starts. Otherwise all $2^j$ subset products of $j$ of them are distinct positive integers at most $X^j<q^\ell$ for large $k$, and all are roots of the displayed equation, which has just $q-1$ classes. This discards at most $rU$ rows. The remaining entries in the basis columns have at most $(1+\lfloor H^4\rfloor)^r$ patterns, proving the assertion by linearity.

There are at most $U$ triples $(a_p,m_p,R_p)$ since $m_p\le WH^2/\log 2$. Rows with no designation cost at most one base per $a_p,R_p$ by monotonicity and may be discarded. By the collision lemma of [OddArrows, Section 3](OddArrows.md) we can discard at most $U$ more rows to make the remaining designated arrows in this range injective. Indeed use the lemma with height parameter $\log(2P')$ for $P'=\exp(2H^2 W)$. All bases, targets, exponents and logarithms of residuals fit the required bounds. The count is a fixed power of $H^2W$, hence at most $U$ even after summing over pairs of triples.

## 2. Slow arrows at small labels

The next assertion concerns $x,y\in[2,X]$ integral, $a\ge2$, $m\ge1$, $R$ a positive odd integer, with $a,m\le U$. For fixed $a,m,R$ we bound the number of starts in
$$
                    S_a(x)=R y^m,\qquad y\le x k^{3/4}            \tag{3}
$$
by $k^{4/5}U$ for sufficiently large $k$. The size of $X$ makes a direct use of a fixed-error $X^\epsilon$ point count insufficient. We give uniform estimates in two degree ranges.

### Large degree

Put $D=\lceil1000 F\rceil$. Suppose $d=\max(a,m)>D$. Take all $L=(D+1)(D+2)/2$ monomials in $x,y$ of total degree at most $D$. On a multiplicative interval $x_0\le x\le(1+\delta\rho)x_0$ take $\rho=1/(10a)$ and $\delta=k^{-1/8}$. Use $x_0$ equal to the smallest solution value in the interval, adjusting the interval after choosing it. There are $O(1+a\delta^{-1}\log X)$ such intervals by taking the next uncovered solution in increasing order.

Write $x=x_0 w$ and $y_0=(S_a(x_0)/R)^{1/m}$. In the complex disk $|w-1|\le\rho$,
$$
             \left|S_a(x_0w)/S_a(x_0)-1\right|
                      \le (1+\rho)^a-1<1/2.
$$
Hence the branch $y=y_0(S_a(x_0w)/S_a(x_0))^{1/m}$ through $y_0$ is holomorphic and bounded by $2X$. The monomials are bounded by $(2X)^D$.

The determinant of values of these monomials at any $L$ solutions in that interval has absolute value at most
$$
 (L!)^2(2X)^{DL}(1-\delta)^{-L}\delta^{L(L-1)/2}.
$$
Indeed expand at $w=1$ and apply Cauchy's coefficient bound. Distinct Taylor degrees are necessary for a nonzero term. Order them, subtract $0,1,\ldots,L-1$ and sum independent geometric series, as in [OddArrows, Section 3.3](OddArrows.md). The logarithm of this bound divided by $L$ is at most
$$
             2\log L+D\log(2X)+1-(L-1)(\log k)/16<0
$$
for large $k$, since $D\ge1000F$. Integrality forces vanishing. There is a nonzero polynomial of degree at most $D$ vanishing at all the solutions in the interval, also when fewer than $L$ occur. The curve in (3) is absolutely irreducible by Eisenstein in $y$ at a simple root of $S_a$, of degree $d>D$. Bézout gives at most $Dd$ solutions in the interval. This costs $k^{1/8}U$ in total.

### Small degree

Now $a,m\le D$. We detail the dependence on degree in [Definable, Section 2](Definable.md). We may assume $R\le 2X^a$, hence
$$
 \omega(R)=O(HF^2/J),\qquad
                  (a+1)^{\omega(R)}=k^{o(1)}.                  \tag{4}
$$
Indeed the product of $s$ distinct primes is at least $s!$ and $F^2\log(2F)=o(J)$. For $m=1$, (3) gives $x\le R k^{3/4}$ and $x^{a+1}\equiv1\bmod R$. Cyclicity at odd prime powers and (4) yield at most $k^{3/4+o(1)}$ starts.

For $m\ge2$ put $n=a+1$, take a primitive $n$th root $\zeta$, and let $L_1=\mathbb Q(\zeta)$, of degree at most $a$. We count the classes of $x-\zeta$ and $x-\zeta^{-1}$ in $L_1^\times/L_1^{\times m}$. A bound by $k^{o(1)}$ requires care when a prime splits.

* Above primes dividing $n$, record valuations of both elements modulo $m$ with at most $m^{2a\omega(n)}$ choices.
* For $q\nmid n$ the factors $x-\zeta^i$, $1\le i\le a$, are pairwise coprime locally above $q$ by separability. At a prime ideal above $q$ the valuation of either chosen factor is therefore zero or the entire valuation of $S_a(x)$. The latter agrees with the valuation of $R$ modulo $m$. Outside $R$ the record is automatic. For $q\mid R$ knowing $x\bmod q$ simultaneously decides which factors vanish at **every** prime ideal above $q$. This costs at most $n$ choices, since $x^n\equiv1\bmod q$.

The resulting joint records number $k^{o(1)}$ by (4). For each factor the number of classes per record is at most $h_{L_1}m^a$, where $h_{L_1}$ denotes the class number. Indeed quotients for the same record generate $m$th powers of fractional ideals. Recording the ideal root class leaves only units modulo $m$th powers, of size at most $m^a$ by the unit theorem including cyclic torsion.

For the class number estimate the power basis discriminant for $\zeta$ is at most $2^{a^2}$ in absolute value by the pairwise root differences. It bounds the field discriminant in absolute value. By the [Minkowski bound and ideal class argument in Sharifi, Section 4.3](https://www.math.ucla.edu/~sharifi/notes/algnum.pdf#page=76), each class has an integral ideal of norm at most $B=\exp(O(a^2))$. There are at most $aB$ prime ideals up to that norm and each ideal counted uses at most $\log_2 B$ factors. Counting ordered products gives $h_{L_1}\le\exp(O(a^4))=k^{o(1)}$.

For fixed classes adjoin $m$th roots of fixed representatives. In a common field of degree $d'\le a m^2$ take algebraic integers $u,v$ with $u^m=x-\zeta$ and $v^m=x-\zeta^{-1}$. Then $w=u-v$ divides $\zeta^{-1}-\zeta\ne0$ and its absolute norm is at most $2^{d'}$. Its conjugates have moduli between $(4X)^{-d'}$ and $4X$. Group each modulus in geometric intervals of ratio $1.1$ and each angle in intervals of width at most $0.1$ radians. Two distinct values in the same bins at every embedding would have difference with absolute norm strictly below $2^{-d'}|\operatorname{Norm} w|\le1$, impossible. Thus there are at most $(O(d'\log X))^{d'}=k^{o(1)}$ possibilities. Each fixes at most $m-1$ values of $v$ by $(v+w)^m-v^m=\zeta^{-1}-\zeta$. This proves the desired bound throughout the small degree range.

## 3. Counting paths

Call the primes at most $X$ small. Mark as stops among them the unique odd-exponent prime if small, all discarded rows and all remaining small starts with $y_p\le X$ and $y_p\le pk^{3/4}$. The latter belong to the shortest range. By Section 2 and the count of parameter triples, the total number of stops is at most $k^{4/5}H^{O(1+r)}$. Choose $c>0$ in (1) sufficiently small that this is at most $k^{9/10}$ for large $k$.

Draw the arrows of small non-stops. Every internal arrow increases the label by a factor exceeding $k^{3/4}$. Every small target has at most one predecessor by injectivity in the shortest range. Every target above $X$ has at most two predecessors, since each range is injective and the top and bottom ranges have disjoint target sets.

Write $M$ for the number of prime divisors above $X$. The small vertices partition into chains ending at small stops or at the last small starts before crossing the threshold. There are at most $k^{9/10}+2M$ chains. If a chain has $\ell$ small vertices, then $3(\ell-1)/4<f$ by the growth factor, so $\ell\le\lceil4f/3\rceil$. Therefore
$$
              k\le M+\lceil4f/3\rceil(k^{9/10}+2M).
$$
Since $F k^{9/10}=o(k)$, this proves (1) uniformly. $\square$

## 4. Checks and limitations

The [checker](source/TailCount-source/verify.py) tests 729 assignments of target labels, 348 root and lifting examples, 1,000 determinant margins and 9,025 admissible systems of chains. Run with `python3 -B verify.py`. These finite checks complement the proof. They do not certify the estimates for all parameters.

The theorem makes no assertion of an explicit usable threshold for $k$. It allows the large primes to be numerous and the residual rank to be large. Even at bounded rank it supplies no contradiction with the known upper bound for $N$. The argument does not establish finiteness or nonexistence.
