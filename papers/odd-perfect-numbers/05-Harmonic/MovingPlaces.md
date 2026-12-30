# Prime powers at moving sets of targets

**Jacob Sussman** · AI-assisted proof draft for review

Let $N>1$ be odd and put
$$
 H=\log N,\quad L=\log H,\quad P=\max_{x\mid N}x,\quad
 a_x=v_x(N),\quad h_x=a_x\log x,\quad n_x=a_x+1,\quad
 s_x=\sigma(x^{a_x}).
$$
Here and below the indices $x$ of components are prime divisors of $N$. Let $F$ be any set of prime divisors, chosen **after** seeing $N$. Write
$$
 W=\sum_{q\in F}h_q,\qquad Q=\sum_{q\in F}q,\qquad
 m=\max\left(1,\max_{\ell\ {\rm odd\ prime}}
          \#\{q\in F:\ell\mid q-1\}\right).
$$
Write $\lambda(q)$ for the smallest odd prime divisor of $q-1$, taking the value $\infty$ if there is none. All limits are as $H\to\infty$. No priority claim is intended.

## 1. A bound with a moving set

Suppose $N$ has exactly one prime $E$ of odd exponent and
$$
             D=N/\gcd(N,\sigma(N)),\qquad \log D=o(H).
$$
This covers odd perfect numbers and odd harmonic numbers with $\tau(N)\equiv 2\bmod 4$. Indeed in an odd perfect number $v_2(\sigma(N))=1$ forces exactly one odd exponent. In the harmonic case the exponent assertion follows from $\tau(N)=\prod_x n_x$. The reduced numerator of $\sigma(N)/N$ divides $\tau(N)$ and exceeds $D$, and $\log\tau(N)=o(H)$.

**Theorem 1.** Fix $A\ge 1$. Suppose
$$
     P\le H^A,\qquad m\le L^{1+o(1)},\qquad QL=o(H).                 \tag{1}
$$
Then, for every fixed integer $B\ge3$, with $c=1-1/A$,
$$
 \boxed{\displaystyle
       \sum_{q\in F}(\min(B,\lambda(q))-1+c)h_q \le cH+o(H).}         \tag{2}
$$
In particular
$$
 \frac WH\le\frac{A-1}{3A-1}+o(1),
 \qquad
 \frac WH\le\frac{A-1}{5A-1}+o(1)\quad
                 \text{if no }q\in F\text{ is }1\bmod3.              \tag{3}
$$
If $\min_{q\in F}\lambda(q)\to\infty$, then $W=o(H)$. The empty list always has $W=0$.

For example if $P\le H^2$, any $\lfloor L\rfloor$ prime divisors below $H^{0.99}$ together carry at most $1/5+o(1)$ of the log size, and at most $1/9+o(1)$ if none is $1\bmod3$. The estimate holds for smaller lists too. There is no bound on exponents or on the total number of prime divisors.

**Unconditional extension.** Section 9 replaces $QL=o(H)$ by $Q\le H\exp(\kappa L/\log L)$ for any fixed $0<\kappa<0.001$, or $0<\kappa<0.002$ when $|F|\le L^{O(1)}$, using a uniform valuation theorem of Bilu, Gun and Hong. This includes $\lfloor L\rfloor$ arbitrary targets up to $H$, even somewhat above $H$.

**Conditional extension.** Taking the classical integer $abc$ inequality specified in Section 5 as input, one may omit $QL=o(H)$ entirely from (1). This includes choosing the $\lfloor L\rfloor$ heaviest prime powers anywhere in the support. The elementary proof under (1) is independent of that input. Section 10 gives a separate conditional estimate without a polynomial bound on $P$.

**Theorem 2.** Suppose instead
$$
  \log E=o(H),\qquad m=o(L),\qquad Q\log(2P)\le H^{1-\eta}          \tag{4}
$$
for some fixed $\eta>0$. Then (2) holds with $c=1$, in particular $W/H\le1/3+o(1)$. This allows $P$ as large as $\exp(H^\gamma)$ with $Q\le H^{1-\gamma-\eta}$ for fixed $0<\gamma<1-\eta$, adjusting $\eta$ slightly. Section 6 gives a more general criterion with no prescribed prime sizes.

These statements complement the [fixed-place result](FixedPlaces.md), the [denominator estimate](OreBudget.md) and the [conditional moving-target estimate](Targets.md). They do not remove all the hypotheses in any of those results. They leave open both a single odd perfect number and families with the mass spread among sufficiently many targets.

## 2. The row estimate and its consequences

For each prime power $x^{a_x}$ and target $q$, measure the contribution of $s_x$ by
$$
 u_{xq}=v_q(s_x)\log q,\quad U_x=\sum_{q\in F}u_{xq},\quad
 b_x=(\log x-L)_+,\qquad z_+=\max(0,z).
$$
We prove in Sections 3–4 under (1), and in Sections 6–8 under (4), that
$$
              \mathcal E=\sum_x(U_x-b_x)_+=o(H).                  \tag{5}
$$
The unconditional proofs of (5) do not use $\log D=o(H)$. The single exceptional row $E$ is treated separately as specified below. We use $\omega(N)=O(H/L)$ by $\omega(N)!\le N$, and $\sum_x\log n_x=\log\tau(N)=o(H)$. For the latter, $a+1\le2^a\le x^{\epsilon a}$ for all sufficiently large primes $x$, with a bounded factor per remaining prime.

To deduce (2), put $d_q=\min(B,\lambda(q))-1$. The weighted incoming sum $\sum_{x,q}d_qu_{xq}$ is at least $\sum_{q\in F}d_qh_q-(B-1)\log D$. The $E$ row contributes $o(H)$ since $U_E\le b_E+o(H)$ and $\log E=o(H)$ in both theorems. On all other rows $n=n_x$ is odd. A positive entry with $x\equiv1\bmod q$ has $v_q(s_x)=v_q(n)$ by lifting the exponent. All these entries together cost at most $(B-1)\log\tau(N)$. Every other positive entry has order $r=\operatorname{ord}_q(x)>1$ dividing $n$ and $q-1$. Hence $\lambda(q)\le r\le n$ and $d_q\le\min(a_x,B-1)$. By (5),
$$
   \sum_{q\in F}d_q h_q
       \le\sum_{x\ne E}\min(a_x,B-1)b_x+o(H).                     \tag{6}
$$
Here $b_x\le c\log x$ with the stated choice of $c$.

We justify removing the rows in $F$ from the right of (6), even for the conditional extension with no bound on $Q$. Put $R=\sum_{q\in F}\log q$. For (4) we have $R\le Q=o(H)$. In the polynomial range $P\le H^A$, for each fixed integer $K\ge3$ at most $Km$ targets have $\lambda(q)<K$. Their log bases sum to at most $Km A L=o(H)$. By (6) with $B=K$, the others have total height at most $H/(K-1)+o(H)$. Taking $K$ arbitrarily large proves $R=o(H)$. Thus rows in $F$ cost at most $(B-1)R=o(H)$ for fixed $B$. This proves (2), in fact with the refinement
$$
 \sum_{q\in F}(d_q+c)h_q+
 \sum_{\substack{x\notin F\\x\ne E}}
        \left(c h_x-\min(a_x,B-1)b_x\right)
       +{\bf1}_{E\notin F}\,c h_E\le cH+o(H).                    \tag{7}
$$
All added terms are nonnegative. Take $B=3$ or $5$ for (3), and take arbitrarily large fixed $B$ when the least allowed order tends to infinity.

## 3. Counting small bases

Ignore $E$ for the moment. At each odd length $n$ the possible targets with order greater than one belong to
$$
   F_n=\{q\in F:\gcd(n,q-1)>1\},\qquad t_n=|F_n|\le m\omega(n).
$$
On a row of length $n$, let $V_x$ sum only the positive entries with order greater than one. The omitted entries have total $o(H)$ by Section 2. Any modulus made from copies of the primes in $V_x$ divides $x^n-1$.

The following counting observation is useful even without the restriction on $P$. Fix $A_0\ge1$ and $0<\delta<1/4$. Suppose we consider only $x\le H^{A_0}$, lengths $2\le n\le L^{o(1)}$ and at each length a list of at most $L^{1+o(1)}$ eligible odd primes. Suppose the primes actually used are $\le H^{A_1}$ for fixed $A_1$. Then
$$
               \sum (V_x-b_x)_+\le \delta L\omega(N)+o(H).        \tag{8}
$$
All little-oh conditions here are uniform over the considered lengths.

Indeed, if $V_x>b_x+\delta L$, multiply individual target copies until obtaining a divisor $M$ with
$$
         b_x+\delta L\le\log M\le (A_0+A_1+1)L.
$$
There are only $\exp(o(L))$ possible moduli per length. For primes below $\sqrt L$ there are $\le\sqrt L$ exponents of size $O(L)$. The other primes have total multiplicity $\le J=O(L/\log L)$, taking an integer upper bound of that order. On a list of size $t\le L^{1+o(1)}$, the possibilities number at most $\binom{t+J}{J}\le(e(1+t/J))^J=\exp(o(L))$. Also $\omega(M)=O(L/\log L)$.

Modulo each odd prime power $q^j$, there are at most $n$ roots of $X^n=1$. In fact writing $n=q^v d$ with $q\nmid d$, there are at most $d$ roots modulo $q$ and at most $q^v$ lifts of each, since two lifts coincide modulo $q^{\max(1,j-v)}$ by lifting the exponent on the difference of their $n$th powers. Thus the Chinese remainder theorem allows at most $n^{\omega(M)}=\exp(o(L))$ residue classes. Since $x\le MH^{1-\delta}$, each class gives at most $1+H^{1-\delta}$ candidates. Even after summing over $n$, these exceptional rows cost $o(H)$ because each has $\log s_x<n\log x=H^{o(1)}$. All remaining rows give (8).

## 4. Polynomially bounded primes

Assume (1). We can drop the exceptional row $E$ at cost $o(H)$ for (5) by the following direct argument. If $n_E\le L^4$ its entire log output is $O_A(L^5)$. Otherwise use the long-row argument below with all $|F|$ targets in this row. To ensure its shallow terms are negligible, note that $|F|^2\le 2Q$ by distinctness, so $|F|\log E=o(H)$.

First take odd lengths $n\le L^4$. Set $D_0=(1+m/L)(\log L)^4=L^{o(1)}$. For $n\le D_0$, apply (8) with $A_0=A_1=A$. For $D_0<n\le L^4$, consider rows with $V_x\ge\delta h_x$ and let
$$
                  s=\left\lceil\frac{2t_n}{\delta(n-1)}\right\rceil.
$$
For large $H$ these rows have $1\le s\le t_n$. The largest $s$ entries, padding the list with zeros, give a modulus $M$ of log size at least $2\log x$ by averaging. Now $s=O_\delta(1+L/(\log L)^3)$ since $t_n=O(m\log L)$. Specifying the chosen primes, their multiplicities $\le O_A(L^5)$ and one of at most $n$ roots per nonzero prime power costs $O_{A,\delta}(s\log L)=o(L)$ in the logarithm of the count. Each specification allows at most one $x$ since $x<M$. These rows cost $o(H)$, including the sum over all the lengths. The other rows of this range cost $\le\delta H$.

For $n>L^4$ remove length contributions by using
$$
              M_{xq}=q^{\max(0,v_q(s_x)-v_q(n))}.
$$
The loss sums to at most $\log\tau(N)$. Whenever $M_{xq}>1$, lifting the exponent gives $x^{q-1}\equiv1\bmod M_{xq}$. This follows by first taking the order of $x$ modulo $q$, which divides both $n$ and $q-1$. Entries with $\log M_{xq}\le 2\log x$ contribute $o(H)$ altogether. Indeed on odd lengths $t_n\le m\log_2 n=O(mL)$ as $n\le 2H$, and $\sum_{n_x>L^4}\log x\le H/(L^4-1)$. The $E$ row was accounted for above.

For the remaining entries fix a target $q$.

* At levels $2\log x<\log M_{xq}\le 10A L$, there are at most $q-1$ bases at each of $O_A(L/\log q)$ levels, by the root bound and $x<M_{xq}$. This costs $O_A(qL^2/\log q)$.
* Above $10A L$, all bases satisfy $X^{q-1}=1$ modulo the same $q^{\lceil 10A L/\log q\rceil}>P^2$. Products of two such primes, allowing repetitions and ignoring order, are distinct roots below the modulus. Hence there are at most $\sqrt{2q}$ bases. The largest log entry costs at most $(q-1)\log P$. The second largest costs at most $2\lfloor\sqrt q\rfloor\log P$. Otherwise for the top two bases $x,y$ all the products $x^i y^j$, $0\le i,j\le\lfloor\sqrt q\rfloor$, would be below the smaller modulus and give more than $q-1$ distinct roots. Thus this part costs $O(q\log P)$ per target.

For $q\ge H^{1/4}$ the first bound is $O_A(qL)$ and for all smaller $q$ combined it is $O_A(H^{1/2}L^2)$. This gives $o(H)$ by (1). Letting $\delta$ tend to zero proves (5).

## 5. An extension using only integer abc

We take as a separate input that for each $\rho>0$ there is $K_\rho\ge1$ such that
$$
      w\le K_\rho\,\operatorname{rad}(uvw)^{1+\rho}
$$
for positive pairwise coprime $u+v=w$. See [Andrew V. Sutherland's verification report, ClassicalABC](https://math.mit.edu/~drew/abc/), in particular the statement named **abc.variants.lt_constant_mul** at the reported OpenAI source revision d8a83e95f278. We have not replayed that external development. Results invoking this input are labeled conditional. No number-field or logarithmic frame inequality is assumed.

For any subset of entries of one row let $U^*$ denote their total and $R^*$ the sum of $\log q$ over their distinct positive targets. Applying the input to
$1+(x-1)s_x=x^n$ is legitimate since $x^n$ and $x^n-1$ are consecutive. The log radical is at most $2\log x+\log s_x-U^*+R^*$. As $\log s_x\le(n-1)\log x+\log 2$, this yields
$$
          U^*\le\log x+\rho n\log x+R^*+O_\rho(1).                \tag{9}
$$

Suppose $P\le H^A$ and $m\le L^{1+o(1)}$, allowing arbitrary $Q$. For $n\le L^4$ the proof of Section 4 still applies, including the trivial bound on the $E$ row. For longer odd rows use (9) on the order-greater-than-one entries. Each $R^*\le O_A(mL^2)$ and there are $O(H/L^4)$ such rows, so their radical costs sum to $o(H)$. For the single $E$ row the cost can be as large as $R=\sum_{q\in F}\log q$. This requires some care before using Section 2.

First use the estimate only on ordinary rows, obtaining $\sum_{x\ne E}(U_x-b_x)_+=o(H)$ by letting $\rho\downarrow0$. For fixed $K\ge3$ put $T=\{q\in F:\lambda(q)\ge K\}$. Write $W_T=\sum_{q\in T}h_q$ and $R_T=\sum_{q\in T}\log q$. Applying the weighted argument of (6) on $T$ with $B=K$, the ordinary rows send at most $H/(K-1)+o(H)$ to $T$. By (9) the $E$ row sends at most $R_T+o(H)$, since $\log E=o(H)$ and $\rho$ is arbitrary. The incoming amount is at least $W_T-\log D$. But $R_T\le W_T/2+\log E$ because every other exponent is at least two. Thus
$$
               W_T\le 2H/(K-1)+o(H).
$$
The remaining targets have total log bases at most $Km A L$. Sending $K$ to infinity proves $R=o(H)$, so (9) for $E$ now proves (5) on the whole system. This step uses $\log D=o(H)$ for general $F$. If $R=o(H)$ is given in advance, no denominator hypothesis is needed for (5).

## 6. Unrestricted prime sizes and a small number of large entries

Write $J_q(k)$ for the sum of the $k$ largest $u_{xq}$ at $q$, padding with zeros.

**Theorem 3.** Let $N$ have exactly one prime of odd exponent. For each $\epsilon>0$ there is $C_\epsilon$ such that for all sufficiently large $H$, uniformly over $N,F$,
$$
 \boxed{\displaystyle
   \mathcal E\le \epsilon H+\sum_{q\in F}J_q(k_q),\qquad
   k_q=\omega(q-1)+\lceil\exp(C_\epsilon m)\rceil .}              \tag{10}
$$
There is no restriction on $P,Q,|F|,\log E$ or the exponents. If the sum on the right is $o(H)$ for every fixed positive constant in the exponential, (5) follows. In fact, the proof selects at most $k_q$ entries per column whose removal leaves row excess at most $\epsilon H$. These selected entries need not be the largest. Restoring them increases row excess by at most their sum, giving (10).

Under (4), $\omega(q-1)=O(L)$ and $\exp(C_\epsilon m)=H^{o(1)}$. Lifting the exponent gives $u_{xq}\le (q-1)\log P+\log(2H)$ for every positive entry. Thus the rightmost sum in (10) is $O(H^{o(1)}Q(\log(2P)+L))=o(H)$. This proves (5) and Theorem 2. Another sufficient condition for (5) is
$$
   m=o(L),\qquad \max_x h_x\le H^{1-\eta},\qquad
   \sum_{q\in F}(1+\omega(q-1))\le H^{\eta/2}
$$
for fixed $0<\eta<1$, by $u_{xq}\le h_x+\log 2$. Here $R=o(H)$ as well, so (2) follows with $c=1$ when the denominator condition holds.

We prove (10) with a small parameter $0<\delta<1/8$. Constants in the allowed count of removed entries may depend on $\delta$. All errors in the excess have absolute bound $O(\delta H)+o_\delta(H)$. If $m>L$ the exponential can cover all rows, so assume $m\le L$. Remove the $E$ row at one entry per column. Order-one entries on other rows are charged to the error via $\log\tau(N)$, and we work with $V_x$ from Section 3. We have $\sum_x U_x\le\sum_x\log s_x\le 2H$.

## 7. Bounded and intermediate lengths

Choose a fixed integer $n_0>1+8/\delta$. Consider first $n\le n_0$. For $x\le H^{1/\delta}$ apply (8) with $A_0=1/\delta$ and $A_1=n_0/\delta$, since all active primes divide $s_x<x^n$. For larger $x$ the rows with $V_x\le(1+\delta)\log x$ have excess at most $2\delta\log x$ each, using $L<\delta\log x$.

For the exceptions, fix $n$ and consider a band $J\le V_x<(1+\delta/4)J$. Write $t=t_n$, necessarily positive. Round the entries counted in $V_x$ down to multiples of $h=\delta J/(8t)$. Their sum after rounding is at least $(1-\delta/8)J>\log x$. There are $\exp(O_\delta(t))$ resulting integer vectors since the sum of the units is $O_\delta(t)$. For a vector $(j_q)$ use the modulus
$$
                   M=\prod_{q\in F_n}q^{\lceil j_qh/\log q\rceil}.
$$
It divides $s_x$ and exceeds $x$. There are at most $n^t$ roots modulo $M$ and at most one base per residue. As $t\le m\omega(n)$, there are at most $\exp(O_\delta(m))$ such rows per band, including all $n\le n_0$.

Now take
$$
          n_0<n\le N_* = C_\delta m^2\log^2(2m)
$$
with a sufficiently large constant to be specified in Section 8. Rows with $V_x<\delta h_x$ cost at most $\delta H$. For the others fix $n$ and a band $J\le V_x<2J$. With $t=t_n$ put
$$
          s=\lceil 8t/(\delta(n-1))\rceil\le t,\qquad h=J/(2t).
$$
The top $s$ entries sum to at least $sJ/t$. Rounding them down in units of $h$ leaves at least $s$ units. Reduce counts further to exactly $s$ and use the same modulus as above. Its log size is at least $sh\ge4J/(\delta(n-1))>\log x$. The number of bases is at most $\binom ts 4^s n^s$, by choosing the positions, distributing $s$ units and counting roots. Its logarithm is
$$
       O_\delta((t/n+1)\log(2n))=O_\delta(m),
$$
since $t\le m\log_2 n$, $t/s\le n$ and $n\le N_*$. The number of possible lengths is polynomial in $m$ for fixed $\delta$.

In either exceptional family there are hence at most $K=\lceil\exp(C'_\delta m)\rceil$ values in the row list $(V_x)$ per geometric band of ratio $1+\delta/4$ or $2$, respectively. Remove the $D'$ largest exceptional rows of each family, or all if fewer. The largest remaining value is at most $2H/D'$. The total remaining is at most $O_\delta(KH/D')$ by summing geometric bands down from the maximum. Taking $D'$ a sufficiently large $\delta$-dependent multiple of $K$ gives total at most $\delta H$ per family. Each removed row costs at most one removal per column.

## 8. Long rows and simultaneous orders

On a row of odd length $n>N_*$ the orders $r_q>1$ contributing to $V_x$ satisfy
$$
           \sum_q\log r_q\le m\log n.                             \tag{11}
$$
Indeed each prime $\ell\mid n$ occurs in at most $m$ of the $r_q$, with exponent at most $v_\ell(n)$. Consequently at most $2m$ orders exceed $\sqrt n$. Entries of order at most $\sqrt n$ sum on this row to at most
$$
                m\log_2(n)\sqrt n\log x+\log n,
$$
by lifting the exponent. Choose $C_\delta$ so the first term is at most $\delta h_x$ throughout this range, possible since $\log n/\sqrt n$ eventually decreases. Of the remaining entries keep only those with
$$
                  u_{xq}\ge\delta h_x/(2m),
$$
losing at most $\delta h_x$ more. Increase $C_\delta$ if necessary so that $\log n\le\delta h_x/(4m)$ and $n-1>8\delta^{-3}m$ throughout. All errors so far sum to $O(\delta H)+o(H)$.

Fix $q$ and a band $J\le u_{xq}\le T J$ of these kept entries, with $T=\delta^{-2}$. Put $r_x=\operatorname{ord}_q(x)$. We have
$$
 v_q(x^{r_x}-1)\log q\ge u_{xq}-\log n_x\ge J/2,\qquad
 \log x\le\frac{2m T J}{\delta(n_x-1)}<J/2 .
$$
Thus all such $x$ lie below $M=q^{\lceil J/(2\log q)\rceil}$ and satisfy $x^{r_x}=1\bmod M$. For two distinct bases $x,y$ form products $x^i y^j$ with
$$
     0\le i\le\frac{\delta(n_x-1)}{16Tm},\qquad
     0\le j\le\frac{\delta(n_y-1)}{16Tm}.
$$
All are distinct and have log size at most $J/4$. Each is a root of $X^{\operatorname{lcm}(r_x,r_y)}=1$ modulo $M$. Comparing the product count with the number of roots, using $r_x\le n_x$ and $r_y\le n_y$, gives
$$
             \gcd(r_x,r_y)\le B_0=\lceil (32Tm/\delta)^2\rceil .
$$

There are at most $K_q=\omega(q-1)+O_\delta(m^4)$ entries per band. To see this, orders $\le B_0$ give at most $\sum_{j\le B_0}j$ roots in total. Larger orders with a prime power divisor exceeding $B_0$ can each be assigned a different underlying prime dividing $q-1$, by the gcd bound. Every remaining larger order has a divisor in $(B_0,B_0^2]$ by multiplying its prime factors until first crossing $B_0$. These divisors must all be different. We can use the integer $K_q=\omega(q-1)+3B_0^2$.

Write $Z$ for the sum of kept entries at this $q$, skipping the case $Z=0$. Remove the $K_q$ largest kept entries, or all if fewer. Before removal fewer than $\delta K_q$ entries were above $Z/(\delta K_q)$, and at most $K_q$ were in the band $[\delta Z/K_q,Z/(\delta K_q)]$. Hence at most $\delta K_q$ entries survive in the band, each at most $Z/K_q$. Those below the band sum to at most $\delta Z/(1-1/T)\le2\delta Z$ by the same band count on successively smaller scales. This leaves at most $3\delta Z$. Summing over $q$ costs at most $6\delta H$.

Combining the counts, all selected removals at a column fit within $\omega(q-1)+\lceil\exp(C_\epsilon m)\rceil$ for sufficiently small $\delta$ and large $C_\epsilon$. This proves (10).

## 9. A wider unconditional range

Suppose $P\le H^A$, $m\le L^{1+o(1)}$ and
$$
                Q\le H\exp(\kappa L/\log L),
                 \qquad 0<\kappa<0.001 .
$$
Use the short-length proof in Section 4 through $n\le L^7$ instead of $L^4$. The only changes are $O_A(L^8)$ for the multiplicity and row cost bounds, and a larger absolute constant in $t_n=O(m\log L)$. For longer rows remove the length contributions as before. The entries $\log M_{xq}<L^3$ together cost $o(H)$. Indeed the ordinary rows here are $O(H/L^7)$ in number with $O(m L)$ eligible targets each, and the single exceptional row has at most $\sqrt{2Q}$ targets.

For each $q$, at most $O_A(L)$ rows have $\log M_{xq}\ge L^3$. Otherwise select $d=\lceil A L/\log 2\rceil+1$ of their bases. The $2^d$ subset products are distinct, have log size at most $d A L<L^3$, and all solve $X^{q-1}=1$ modulo $q^{\lceil L^3/\log q\rceil}$, impossible since $2^d>q-1$. Put $Y=\sqrt H/L^3$. For $q\le Y$ the bound $\log M_{xq}\le(q-1)\log P$ thus costs $O_A(Y^2L^2)=o(H)$ in total.

By [Bilu, Gun and Hong, Theorem 1.4](https://arxiv.org/pdf/2108.09857#page=3) applied to the nonzero rational integer $x>1$, of degree one and absolute logarithmic height $\log x$, for $q\ge \exp(80000)$,
$$
   v_q(x^{n_x}-1)
       \le q\exp\left(-0.002\,\frac{\log q}{\log\log q}\right)
                    \log x\,\max(1,\log n_x).
$$
We use this only as $H\to\infty$ with $q>Y$. The exponential is at most $\exp(-(0.001-o(1))L/\log L)$. Multiplying by $\log q$, summing at most $O_A(L)$ times per prime and using the bound on $Q$ gives $o(H)$. This proves (5).

If $|F|\le L^C$ for a fixed $C>0$, take instead $Y=H/L^{C+4}$. The smaller primes then cost $O_A(|F| Y L^2)=o(H)$ and for larger primes the constant $0.001$ becomes $0.002$. This proves the claimed wider range.

## 10. Charging the selected entries once per row and target

Here we again take the separate integer $abc$ input of Section 5. A consequence of the proof of Theorem 3 is that for every $\epsilon>0$, with a sufficiently large $C_\epsilon$,
$$
    \mathcal E\le \epsilon H+e^{C_\epsilon m}L+
       \sum_{q\in F}\left(\omega(q-1)+\lceil e^{C_\epsilon m}\rceil\right)\log q.
                                                                    \tag{12}
$$
To see this, keep the selected removals of Sections 6–8. If $m>L$ the second term alone suffices. Otherwise charge the entire $E$ row and the exceptional rows selected in Section 7 by (9) after subtracting $b_x$, paying at most $L+\rho n_x\log x+R^*+O_\rho(1)$ per row in excess. There are at most $\exp(O_\delta(m))$ such rows. On the long rows, apply (9) just to the removed entries, paying the full $\log x$ term there. Over these rows $\sum\log x\le H/(N_*-1)$, which can be made $\le\delta H$. Each row is charged by (9) at most once. Hence the total $\rho$ term is at most $2\rho H$ and the constant costs are $o_\rho(H)$. Each $\log q$ occurs at most $k_q$ times in the radical costs. Add the excess on the remaining entries, choosing $\delta,\rho$ sufficiently small in terms of $\epsilon$. This proves (12).

For example (5) follows conditionally when $m=o(L)$, $R\le H^{1-\eta}$ for a fixed $\eta>0$, and $\sum_{q\in F}\omega(q-1)\log q=o(H)$. The last condition holds if $\sum_{q\in F}(\log q)^2=o(H)$. With $\log E=o(H)$ and the denominator hypothesis, this gives (2) with $c=1$ without any upper bound on $P$ beyond the size of $N$. This argument uses no simultaneous height conjecture. The cost $\omega(q-1)$ in (12) can matter for a very large moving prime.

## 11. Checks and scope

Run [verify.py](source/MovingPlaces-source/verify.py) with Python 3.10 or later. The exact checks exercise local lifting, eligible orders, prime-power roots, products of distinct bases, the weighted denominator inequality and the geometric tail estimate. They do not formally verify the proof, certify the external input or give a numerical cutoff.

The distinction between controlling a list and controlling all possible components matters. For instance, if $P\le H^2$ and the log size is spread over many comparable components, even a ceiling of $1/5$ for every list of $\lfloor L\rfloor$ components can leave almost all the size unaccounted for. Conversely (10) alone permits a few large entries per column to carry a substantial fraction of the total. Neither bound alone forces a deficit in the complete system of divisibility equations.
