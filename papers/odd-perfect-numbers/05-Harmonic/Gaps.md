# Small gaps between primes in a divisor sum

**Jacob Sussman** · AI-assisted proof draft for review

A prime $q$ that divides $1+p+\cdots+p^a$ must divide the same polynomial evaluated at $p-q$. If $p$ and $q$ are close together, this second value is small. We use this twice. First the divisor sum equations force many close pairs if the exponents and prime sizes are sufficiently restricted. Then we treat the mixture of squares and fourth powers by finding the two different scales on which the equations force closeness.

Let $N>1$ be odd. Use natural logarithms, and put
$$
 H=\log N,\quad P=\max_{p\mid N}p,\quad L=\log(2P),\quad
 \frac{\sigma(N)}N=\frac UV,\quad (U,V)=1,\quad B=\log U .
$$
Indices $p,q$ are primes. Write $a_p=v_p(N)$, $h_p=a_p\log p$. For an integer $M\ge2$ define
$$
          T=\{p\mid N:a_p>M\},\qquad t=|T|,\qquad
          W=\sum_{p\in T}h_p.
$$

## 1. Main results

**Theorem 1.** Suppose $H\to\infty$ with $B=O(\sqrt H)$. Fix $M\ge2$ and $0\le\epsilon<1/(3M-1)$. If $P\le H^{1+\epsilon}$, then
$$
 \boxed{\displaystyle
     W\ge H^{1-2\epsilon-o(1)},\qquad
     t\ge H^{1/2-5\epsilon/2-o(1)}.}                                    \tag{1}
$$
In particular if all but a bounded number of exponents are at most $M$ then
$$
                \boxed{\displaystyle P\ge H^{3M/(3M-1)-o(1)}.}           \tag{2}
$$
For $M=2$ the strict range $\epsilon<1/5$ still gives a positive power in (1). No bound is imposed on the sizes of the exceptional exponents. The argument uses no conjectural height input.

**Theorem 2.** Under the same hypothesis on $B$, if $P\le H(\log H)^A$ for a fixed $A\ge0$, put
$$
               M=\left\lfloor\frac{\log H}{(3A+20)\log\log H}\right\rfloor .
$$
Then $W\ge H^{1-o(1)}$ and $t\ge H^{1/2-o(1)}$.

**Theorem 3.** Fix a prime $\ell\ge5$. Let $T_*$ consist of **all** primes of $N$ with exponents outside $\{2,\ell-1\}$, with count $t_*$ and log weight $W_*$. There is no bound on $B$ in the next two displayed inequalities. There is $c_\ell>0$ such that with $Y=c_\ell H^{3/2}$ we have, without any restriction on $P$,
$$
        \boxed{\displaystyle
        (B+W_*)\log H+\sum_{\substack{p\mid N,\ p\notin T_*\\p>Y}}h_p
                  \gg_\ell H.}                                             \tag{3}
$$
If $B=O(\sqrt H)$ and $P\le Y$ then $W_*\gg_\ell H/\log H$ and $t_*\ge H^{1-o(1)}/\sqrt P$. In particular under this bound on $B$, a bounded number of exceptional exponents forces $P\gg_\ell H^{3/2}$.

**Theorem 4.** With $\ell=5$, fix $3/2\le C<225/148$. Then
$$
 \boxed{\displaystyle B+W_*+\sum_{\substack{p\mid N,\ p\notin T_*\\ p>H^C}}h_p
                            \ge H^{3-4C/3-o(1)}.}                            \tag{4}
$$
In particular if $B=O(\sqrt H)$ and $P\le H^C$ then $t_*\ge H^{3-11C/6-o(1)}$. Under the same bound on $B$, a bounded number of exponents outside $\{2,4\}$ forces $P\ge H^{225/148-o(1)}$. The coefficient $225/148$ is about $1.52027$. The key is a second use of the small difference argument, after rescaling the logarithms of some of the quadratic bases.

All four theorems apply to a hypothetical odd perfect number, where $U=2$, and to odd squares of bounded score in the [feedback test](../19-Feedback/Feedback.md). Indeed if $1<U/V<2$ and $(\log V)(\log U)\le C\log(U/V)H$, then $\log V\le\sqrt{C H\log2}$ and $B\le\log V+\log2$. The estimates apply at the scale of the square itself, even if it lies inside a much larger number.

These are necessary conditions. In particular the $o(1)$ exponents do not supply a numerical cutoff. No priority claim is intended.

## 2. Accounting for lost factors

For $Z$ a product of full prime power components of $N$, write $U_Z/V_Z=\sigma(Z)/Z$ in lowest terms and $B_Z=\log U_Z$. We allow $Z=1$. Multiplicativity gives
$$
                 B_Z\le B+\log(N/Z).                                      \tag{5}
$$
In fact, in multiplying the two reduced ratios, the part of $U_Z$ that cancels must divide $V_{N/Z}$, which divides $N/Z$.

Put $n_p=a_p+1$, $S_a(x)=1+x+\cdots+x^a$ and $s_p=S_{a_p}(p)$. Use rows and columns indexed by the primes of $Z$. At each $q\mid Z$ retain copies of $q$ in the $s_p$ up to capacity $a_q$, in any order. Thus the retained multiplicities $m_{pq}$ have
$$
 0\le m_{pq}\le v_q(s_p),\quad c_q=\sum_p m_{pq}=\min(a_q,v_q(\sigma(Z))),
 \qquad d_p=\sum_q m_{pq}.
$$
All unretained factors, including all primes outside the support, are charged to the row of origin. With $b_p=\log s_p-\sum_q m_{pq}\log q$,
$$
            \sum_p b_p=B_Z,\qquad
            \sum_q (a_q-c_q)\log q=\log V_Z\le B_Z.                         \tag{6}
$$
These follow from the common factor $\gcd(Z,\sigma(Z))$. Every positive $b_p$ is at least $\log2$.

## 3. How many copies can have a small difference?

Assume in this section that $a_p\le M$ on $Z$. Let $\Delta=\sum_p(a_p-d_p)_+$ with $x_+=\max(x,0)$. The sum of excesses $\sum_p(d_p-a_p)_+$ is at most $\Delta$ by the column capacities. If $d_p<a_p$ and $b_p=0$, then $p^{a_p}<s_p\le P^{a_p-1}$. Hence
$$
                  \Delta\le M(P^{1-1/M}+B_Z/\log2).                         \tag{7}
$$

For $x>0$ integration of $1-1/x$ gives $x-1-\log x\ge (x-1)^2/(2\max(1,x))$. Apply this at $x=q/p$ and multiply by $p$. We obtain
$$
\begin{aligned}
 \frac{1}{2P}\sum_{p,q}m_{pq}(p-q)^2
 &\le \sum_{p,q} m_{pq}\big(q-p-p\log(q/p)\big)\\
 &=\sum_p\big[(c_p-a_p)p+(d_p-a_p)p(\log p-1)
              +p(b_p-\log(s_p/p^{a_p}))\big]\\
 &\le P(L\Delta+B_Z).
\end{aligned}                                                               \tag{8}
$$
Here $\log p-1>0$ since all bases are odd primes.

In the other direction, $m_{pq}>0$ forces a nonzero even difference $u=p-q$ since $p\nmid s_p$. Then $q\mid S_{a_p}(u)$, a **nonzero** integer since $|u|\ge2$. For fixed $u$ and $a_p=a$ each $q$ determines $p$, and the product of these distinct $q$ divides $|S_a(u)|\le(2P)^a$. Even after multiplicities the total weight at one difference is bounded by
$$
          \sum_{p-q=u}m_{pq}\log q\le M\sum_{a=1}^M aL\le M^3 L.
$$
Consequently for every real $X>0$, splitting at $|u|=X$ yields
$$
 \log Z-B_Z\le\sum_{p,q}m_{pq}\log q
        \le 2M^3 L X+\frac{2P^2 L(L\Delta+B_Z)}{X^2}.                        \tag{9}
$$
Use $Z=\prod_{p\notin T,\ p\mid N}p^{a_p}$, so $\log Z=H-W$ and $B_Z\le B+W$. Put $G=(H-B-2W)_+$. For $G>0$ take $X=G/(4M^3L)$. Equations (7) and (9) now give the uniform inequality
$$
                 G^3\ll M^7 L^4 P^2(P^{1-1/M}+B+W).                        \tag{10}
$$
For $G=0$ it is automatic.

## 4. Can a few large exponents supply each other?

We show, for $B=O(\sqrt H)$, an estimate uniform in $M\ge2$,
$$
                W\le P^{o(1)}(B+t\sqrt{MP}).                              \tag{11}
$$
In fact (11) applies to any set $T$ provided only that its complement has exponents at most $M$. The order count, column argument and entropy estimate are adapted from [Energy](Energy.md). The distinction here is that we keep only a submatrix on $T$ and must also control what the deleted columns cost.

First take the allocation of Section 2 with $Z=N$. For any positive entry put $d=\operatorname{ord}_q(p)$. Since $d\mid n_p$ and $d\mid q-1$, lifting the exponent at the odd prime $q$ gives
$$
       e_{pq}:=(m_{pq}-v_q(n_p))_+\le v_q(p^d-1)=v_q(p^{q-1}-1).            \tag{12}
$$
In fact $s_p$ divides $p^{n_p}-1$, and $q\nmid d$. Put $e_{pq}=0$ at zero entries. In each row replacing $m$ by $e$ costs at most $\log n_p$ in log weight. As $e_{pq}\log q\le PL$, (6) implies
$$
          H-B\le P^3L+\sum_p\log n_p\le P^3L+H/4+O(P)
$$
using $\log(1+a)\le a\log(3)/4+O(1)$. Therefore $H\ll P^3 L$, $P\to\infty$, and $\log(2H)=O(L)$. In particular $\tau(n_p)=P^{o(1)}$ uniformly, where $\tau$ counts divisors. For every $\delta>0$, $j+1\le r^{j\delta}$ for all $j\ge0$ at all large enough primes $r$, and the ratio is bounded at each of the finitely many remaining primes, giving $\tau(n)\ll_\delta n^\delta$.

For each $p\in T$ group its recipients by $d\mid n_p$. Within one group all $q$ are $1$ modulo $d$, so there are at most $P/d$ of them. Also the product of all $q^{e_{pq}}$ there divides $p^d-1$. Thus
$$
        \sum_{q\notin T}m_{pq}\log q\le\log n_p+
            L\sum_{d\mid n_p}\min(d,MP/d)\le P^{o(1)}\sqrt{MP}.              \tag{13}
$$
The same order count bounds the total number of distinct recipients anywhere in the row by $P^{1/2+o(1)}$, using $\min(dL/\log3,P/d)$ since every recipient divides $p^d-1$.

Restrict to $T\times T$. Put $w_{pq}=m_{pq}\log q$, let $R_p,C_p$ be the row and column totals there, and write $b'_p=\log s_p-R_p$. By (13),
$$
                 \beta=\sum_{p\in T}b'_p\le B+t P^{o(1)}\sqrt{MP}.
$$
We bound $D=\sum_{q\in T}(C_q-\max_{p\in T} w_{pq})$. Empty lists have maximum zero. First use the smaller entries $e_{pq}\log q$, as restoring the omitted weight adds at most $\sum_{p\in T}\log n_p=O(tL)$ to $D$.

In each column the second largest of the smaller weights is at most $2\sqrt q L$. Indeed if two exceed this, let $f$ be the lesser of the two exponents $e_{pq}$. By (12) all products $p_1^i p_2^j$ of these two bases with $0\le i,j\le\lfloor\sqrt q\rfloor$ satisfy $x^{q-1}=1\bmod q^f$. They are distinct positive integers less than $q^f$, and there are more than $q-1$. This is impossible since the $q-1$ roots modulo $q$ each lift uniquely by the nonvanishing derivative.

Likewise fewer than $k=\lceil L/\log 2\rceil+1$ entries of a column can have $e_{pq}\log q>4L^2$. Otherwise all $2^k$ subset products of $k$ such bases are below the common modulus, since $kL\le4L^2$, giving the same contradiction. The entries below or at this threshold cost $O(L^2)$ each and can be counted over all rows by the distinct recipient bound following (13). The larger ones after a maximum cost $O(L^2\sqrt P)$ per column. Thus
$$
                        D\le tP^{1/2+o(1)}.                                \tag{14}
$$

Since $\log s_p\ge h_p\ge C_p$, we have $\sum|\!R_p-C_p|\le2\beta$ by summing the two differences from $\log s_p$. For a list of weights $x_i$ with total $s$, define its entropy as $F(s)-\sum_i F(x_i)$ where $F(x)=x\log x$ and $F(0)=0$. The sum of row entropies differs from that of column entropies by $O(L\beta)$ since the individual entries cancel and $F$ is $O(L)$-Lipschitz on $\{0\}\cup[\log3,2H]$, containing all these weights and totals. For any nonempty positive list with maximum $m$, the entropy is at least $s\log(s/m)\ge s-m$. It is also $O(L)(s-m)$ here, since $m\log(s/m)\le s-m$ and $\log(s/x_i)=O(L)$ for each positive weight. Consequently
$$
                  \sum_{p\in T}(R_p-\max_q w_{pq})\ll L(D+\beta).           \tag{15}
$$

In each nonempty row of the submatrix choose a largest entry, say $m\log q$. With $n=n_p$ put $A_p=(p^n-1)/q^m\ge p-1$, an integer. For an empty row omit the $q$ terms and use $A_p=p^n-1$. We have
$$
       0<\left|-n\log p+m\log q+\log A_p\right|
          =|\log(1-p^{-n})|\le 2p^{-n}.
$$
Apply [Bugeaud, Theorem 1.1, inequality (1.2)](https://arxiv.org/pdf/2209.00275#page=2) with two or three positive rational integers, field degree one and final coefficient one. The logarithm of the coefficient bound $\max(3,n,m)$ is $O(L)$ because $m,n=O(H)$. The integer height factors are at most $L,L,1+\log A_p$, omitting the middle one if necessary. It follows that
$$
 h_p\ll L^3(1+\log A_p),\qquad
 \log A_p=\log(p-1)+b'_p+R_p-\max_q w_{pq}.
$$
Summing and using (14) and (15) gives $W\ll L^4(t+D+\beta)$, proving (11).

## 5. Deductions from the difference bound

For Theorem 1 we may suppose $W<H/4$ when proving the weight bound. Then $G\gg H$ and (10) gives
$$
            P^{1-1/M}+B+W\gg_M H^{1-2\epsilon}/(\log H)^4 .
$$
Both $P^{1-1/M}$ and $B$ are negligible here since $(1+\epsilon)(1-1/M)<1-2\epsilon$ and $\epsilon<1/5$. This proves the first half of (1). The second follows from (11), since $P\le H^{1+\epsilon}$, and implies (2) by taking $\epsilon$ arbitrarily close to $1/(3M-1)$ from below.

For Theorem 2 we have $M^7L^4\ll_A(\log H)^{11}$ and
$$
             P^{1-1/M}\le (H(\log H)^A)^{1-1/M}
                        \le H/(\log H)^{2A+20}.
$$
Again taking $W<H/4$, (10) gives $W\gg_A H/(\log H)^{2A+11}$. The bound on $t$ follows from (11).

## 6. A tail estimate for two lengths

Take $Z$ to be the full product on exponents $2,\ell-1$. Call the two classes $\mathcal A,\mathcal Q$ and their counts $a,b$. Apply Section 2 with this $Z$, so $B_Z\le B+W_*$. Mark as special the bases $3,\ell$, any base of $\mathcal A$ congruent to $1$ modulo $3$ and any base of $\mathcal Q$ congruent to $1$ modulo $\ell$. There are $O_\ell(1+B_Z)$ special bases. Indeed each congruence sends a factor to $3$ or $\ell$ unless some factor is discarded in the row, and the two capacities are bounded. By the prime length condition, a prime dividing $S_{r-1}(p)$ for prime $r$ either equals $r$ or is $1\bmod r$, since the order is $r$ except when the dividing prime $q$ satisfies $p\equiv1\bmod q$ and $q=r$. Hence all retained copies outside special **targets** cross the two classes, and at most $O_\ell(1+B_Z)$ copies hit special targets.

We use the following injection from [Reserve, Section 2](Reserve.md). Each nonspecial $p\in\mathcal A$ with at most two prime factors of $s_p$ counted with multiplicity has a largest target $q>p$ because $s_p>p^2$. Distinct such bases cannot share this target. In fact, two distinct roots $p,p'<q$ give $p+p'+1=q$ by subtraction of their quadratic polynomials. But $p,p'\equiv2\bmod3$ makes the left side $2\bmod3$, and $q\equiv1\bmod3$. The link is used only when the row has kept all its factors.

Let $X=\kappa H$ for a small fixed $\kappa>0$, $Y=X^{3/2}/2$, and $J=\sum_{p\mid Z,\ p>Y}h_p$. All copies at targets $q\le X$ together number at most $(\ell-1)\pi(X)\ll_\ell X/\log X$ by Chebyshev's bound. A quadratic base $p\le Y$ sends at most two copies to targets above $X$ since $s_p<X^3$. Among larger bases there are at most $J/\log Y$ rows and the total number of their copies to targets above $X$ is $O(J/\log X)$ by log weight. Set
$$
               E=1+B_Z+X/\log X+J/\log X.
$$
All except $O_\ell(E)$ quadratic rows thus have at most two output factors, keep them all, are nonspecial and avoid special targets. The injection gives $a\le b+O_\ell(E)$. In the other direction at least $(\ell-1)b-O_\ell(E)$ copies into $\mathcal Q$ must come from $\mathcal A$, using the column deficits in (6) and the special target bound. There are at most $2a+O_\ell(E)$ such copies, counting all rows by the split at $X$. Since $\ell-1\ge4$ it follows that $a+b\ll_\ell E$. Therefore
$$
 H\le W_*+J+(\ell-1)(a+b)\log Y
      \ll_\ell (1+B+W_*)\log H+X+J .
$$
The constants can be chosen independently of fixed $\kappa\in(0,1)$ for sufficiently large $H$ depending on $\kappa$. Taking $\kappa$ small enough absorbs $X$, which proves (3) with $c_\ell=\kappa^{3/2}/2$. The count for $B=O(\sqrt H)$ and $P\le Y$ follows from (11) with $M=\ell-1$ and $T=T_*$. $\square$

## 7. Rescaled logarithms for exponents two and four

Assume on a sequence that the left side of (4) is at most $H^\lambda$ for some $\lambda<3-4C/3$. Keep in $Z$ only the full components with exponent $2$ or $4$ and prime at most $H^C$. By (5), $\log Z=H-o(H)$ and $B_Z\le H^\lambda$. Use the notation and allocation of Section 6 on $Z$ with $\ell=5$. We have $a+b\gg H/\log H$, and every row contains at most $O(\log H)$ copies.

Choose a cutoff $s$ satisfying
$$
                \max(\lambda,16C/25)<s<3-4C/3\le1.                          \tag{16}
$$
Such an $s$ exists precisely under the strict restrictions used here. Write $E_s=H^{s+o(1)}$ as an error bound, allowing fixed powers of $\log H$.

Put aside the special rows, rows with any discard, rows with base at most $H^s$, and rows sending any copy to a special target or a target at most $H^s$. Also put aside any column with unfilled demand. These are $O(E_s)$ vertices, counting a row and its column together, by (6), Section 6 and the column capacities. All their incident copies together number $O(E_s)$ as well. Repeating this exclusion a fixed number of times to include immediate neighbors when needed preserves this bound, since each vertex has degree $O(\log H)$ counting multiplicities. In particular any local statement below using a fixed number of consecutive steps allows an exceptional set of this size.

On the remaining rows every factor is retained, the two classes alternate and bases and targets exceed $H^s$. Each quadratic row has either two or three factors. One is impossible since $2s>C$, and four are impossible since $4s>2C$. Call the types $\mathcal A_2,\mathcal A_3$ according to this number. For $\mathcal A_3$, each target is at most
$$
                     R_s=2H^{2C-2s}
$$
by the other two factors.

**Bounding the quartic bases.** Let $b_{>}$ count *all* quartic bases above $R_s$. They need $4b_{>}-O(E_s)$ copies from ordinary quadratic rows surviving the exclusions. These must come from type $\mathcal A_2$. Any such row sending even one copy above $R_s$ has its largest target there, and the largest targets are distinct by Section 6. Thus $4b_{>}\le2b_{>}+O(E_s)$ and $b_{>}=O(E_s)$. The same bound on the exceptional count applies to type $\mathcal A_2$ bases exceeding $R_s$ by the same injection. This reasoning only puts aside rows having one of the specified defects, with a fixed number of further neighborhoods if required. It does not assume that deleting vertices leaves a closed graph.

**The pattern of copies.** Apart from $O(E_s)$ exceptions each quartic base $q$ is $1\bmod3$ since it receives from quadratic rows. Its output consists of nonspecial quadratic bases, each $2\bmod3$. Since $S_4(q)\equiv 2\bmod3$, the number of its output copies is odd. One is impossible by $4s>C$, and five or more are impossible since
$$
              4(2C-2s)<9s/2<5s
$$
and $q\le R_s$ apart from the allowed exceptions. Thus it sends three copies. Moreover each type $\mathcal A_3$ base $p$ has $s_p\ge H^{3s}$ and hence $p\ge H^{3s/2}/\sqrt2$. Three such targets would already exceed $S_4(q)$, by the same strict inequality.

Write $a_2,a_3$ for the counts of the two quadratic types, omitting the exceptional rows. Counting copies in the two directions gives
$$
       4b=2a_2+3a_3+O(E_s),\qquad 3b=2(a_2+a_3)+O(E_s).
$$
It follows that $a_3=b+O(E_s)$ and $a_2=b/2+O(E_s)$, so $a_2\gg H/\log H$. In particular $2b+O(E_s)$ copies are sent to type $\mathcal A_3$. Since at most two can come from each ordinary quartic row, all except $O(E_s)$ quartic rows send exactly two there and one to type $\mathcal A_2$.

**Rescaling the variance.** All exclusions above were for counting. We retain the full matrix on $Z$ in (17). Give type $\mathcal A_3$ the label $\xi_p=3/2$, and every other vertex the label $\xi_p=1$. Then
$$
           \sum_q m_{pq}\xi_q=a_p\xi_p
$$
except on $O(E_s)$ rows. For quartic rows the sum is $1+2(3/2)$, and for either quadratic type it is the number of copies. Let $z_p=(\log p)/\xi_p$. Expanding the square as in Section 3 gives
$$
\begin{aligned}
  \sum_{p,q}m_{pq}\xi_q(z_q-z_p)^2
    &=\sum_q c_q\xi_q z_q^2
       +\sum_p z_p^2\sum_q m_{pq}\xi_q
       -2\sum_p z_p(\log s_p-b_p)\\
    &\le H^{s+o(1)}.                                                       \tag{17}
\end{aligned}
$$
Indeed $c_q\le a_q$, the second sum differs from $\sum_p a_p\xi_p z_p^2$ by $O(E_s(\log H)^3)$, and $\log s_p\ge a_p\log p$. The $b_p$ term costs at most $O(B_Z\log H)$.

**The small differences.** By (16) choose
$$
                   2C/3-1<\delta<(1-s)/2.
$$
At most $H^{s+2\delta+o(1)}=o(H/\log H)$ copies have $|z_p-z_q|>H^{-\delta}$. Almost every quartic base $q$ sends to a type $\mathcal A_3$ target $x$ with $|z_q-z_x|\le H^{-\delta}$. Thus except for $o(H/\log H)$ such bases,
$$
               \log q\le (2/3)\log x+H^{-\delta}
                              \le (2C/3)\log H+H^{-\delta}.
$$
Only four copies can land at each exceptional quartic base. There remain $\gg H/\log H$ copies from type $\mathcal A_2$ bases $p$ to quartic targets $q$ with this upper bound and $|\log p-\log q|\le H^{-\delta}$. For each such pair,
$$
            0<|p-q|\ll H^{2C/3-\delta}.
$$
As in Section 3, for each difference $v$ all such $q$ divide $v^2+v+1$, allowing $O(\log H)$ distinct targets and at most four copies each. The total is $o(H/\log H)$ since $2C/3-\delta<1$. This contradiction proves (4).

When $B=O(\sqrt H)$ and $P\le H^C$ we get the stated lower bound for $t_*$ from (11) with $M=4$. Indeed $3-4C/3>1/2$ and $3-11C/6>0$ throughout the range. Taking $C$ arbitrarily close to $225/148$ now gives the last assertion. $\square$

## 8. A lower bound in the diagonal box model

Take any odd square $N$ with $1<\sigma(N)/N<2$, and $b=\log(U/V)$. Fix $3/2\le C<225/148$, put $\alpha=3-4C/3$ and let $W_C$ be the combined log weight of the components with exponent outside $\{2,4\}$ **or** base above $H^C$, counting each once. Then (4) says
$$
                         B+W_C\ge H^{\alpha-o(1)}.                         \tag{18}
$$
If $W_C\le H^{\alpha-\eta}$ for any fixed $\eta>0$, it follows that
$$
              \boxed{\displaystyle R(N)=\frac{B(B-b)}{bH}
                                   \ge H^{5-8C/3-o(1)}.}                   \tag{19}
$$
Indeed $B\ge H^{\alpha-o(1)}$ and $0<b<\log2$. In particular the right side grows as a positive power throughout this range. Unlike the [exponent-two bound](../20-Square-Gap/Layer.md), (19) is asymptotic and has a prime-size restriction. It allows both exponents two and four. No complement hypothesis or coprimality of $U$ with $N$ is used.

We can also impose (18) on the [labelled diagonal boxes](../20-Square-Gap/geometry/README.md). For $T'=\sigma(N)$ give each prime $q\mid NT'$ separate coordinates $1\le j\le\max(v_q(N),v_q(T'))$. Put
$$
 z_{q,j}=\sqrt{\log q}\left({\bf1}_{j\le v_q(N)}-{\bf1}_{j\le v_q(T')}\right).
$$
Then $\|z\|^2=\log V+\log U=2B-b$. For any symmetric matrix $M'$ with diagonal one and absolute off-diagonal row sums at most $\epsilon<1$, the bound $2|xy|\le x^2+y^2$ gives
$$
         z^\top M'z\ge(1-\epsilon)\|z\|^2,\qquad
         \frac{z^\top M'z}{2(1-\epsilon)}+\frac b2+W_C
                           \ge H^{\alpha-o(1)}.                            \tag{20}
$$
Thus in the range of (19) even the measured discrepancy $z^\top M'z$ must be at least $H^{\alpha-o(1)}$ if $\epsilon=o(1)$. The cited construction uses $M'_{ij}=w_+-w_-$ for distinct labels, with chart coefficients $(-2w_+,-2w_-)$ for the two signs. The interpretation as absolute shtuka data is conditional on the place system and chart assumptions there. The matrix inequality needs only the stated row sum bound. We use no claimed Langlands theorem. The arithmetic lower bound enters through the divisor sums and the scaled variance in (17).

## 9. Scope and reproducibility

The result for exponents two and four allows a growing number of exceptions. For instance if $P\le H^{3/2}$, at least $H^{1/4-o(1)}$ bases must have other exponents. The same conclusion applies to the odd squares in the feedback test with bounded score under this size restriction. It leaves open both a population with many other exponents and one whose bases are much larger. There is no conclusion that every sufficiently large square has score above one, or that odd perfect numbers do not exist.

Run [verify.py](source/Gaps-source/verify.py) with Python 3.10 or later, assertions enabled. It checks the exact divisibility and trimming identities, the integer upper bound obtained by rounding (8) outwards, the largest-target injection, the two cuts at exponent caps, and the expansion in (17) with rational test values in place of logarithms. It checks the strict inequalities in (16) up to rational parameters very near the endpoint, and the discrepancy calculation with integer test weights. These are finite tests. They do not verify the asymptotic proofs or the external logarithm bound. This draft has not been peer reviewed or formally verified.
