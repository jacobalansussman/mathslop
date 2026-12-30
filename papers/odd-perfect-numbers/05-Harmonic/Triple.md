# An upper bound below the base three under integer abc

**Jacob Sussman** · AI-assisted proof draft for review

Let $N$ be an odd perfect number, $k=\omega(N)$ the number of its distinct prime divisors, and $L=\log N$. All logarithms are natural.

**Theorem 1.** Assume the ordinary integer $abc$ inequality. Then
$$
                       \boxed{\log N\ll 2.9999^k.}
$$
No restriction is imposed on the exponents, branching, or sizes of the prime divisors. [Section 6](#6-a-general-denominator-estimate-and-the-ore-application) gives the same bound for every odd harmonic number.

The classical unconditional bound $N<2^{4^k}$ is due to [Pace Nielsen](https://mathdept.byu.edu/~pace/upper_bound_web.pdf). See also [his later bound including the largest prime](https://mathdept.byu.edu/~pace/BestBound_web.pdf). The improvement here is conditional. We have not optimized the numerical base. The implied constant is not specified.

The first gain comes from applying $abc$ to a partial product. Every completed divisor sum has its prime factors among the bases that have already appeared, apart from 2. This gives base $3+o(1)$. To obtain a strict improvement we analyze the growth necessary for equality. We isolate intervals in which an opening prime $q$ is followed by a closing power $p^n$ with comparable logarithm. We prove that $q$ divides $p^n-1$ and an exact division forces a special form of the rational remainder. A second consecutive interval of this form forces $p=3$ in that second interval.

## 1. A list of events

For $p\mid N$ let $a_p=v_p(N)$, $n_p=a_p+1$ and $S_p=(p^{n_p}-1)/(p-1)$. Order the $2k$ distinct values $p,p^{n_p}$ increasingly, calling the first the opening of $p$ and the second its closing. A prime is open if it has opened and has not closed. Let $O$ and $C$ be the open and closed sets at any point in the list, and put
$$
 A=2\prod_{p\in O}(p-1)\prod_{p\in C}p^{a_p},\qquad
 B=\prod_{p\in O}p\prod_{p\in C} S_p,\qquad d=A-B.
 \tag{1}
$$
These integers are used without reducing the fraction. Initially $A/B=2$ and finally $A/B=1$. An opening multiplies the ratio by $1-1/p$, a closing by $(1-p^{-n_p})^{-1}$.

Before the end $d\ne0$. If $O$ is nonempty then $v_2(A/B)>0$ since the product of the $S_p$ over closed primes contains at most one copy of 2. Otherwise the product of the abundancies on the closed set is strictly less than 2 since it omits at least one prime power.

Set
$$
 s=k^2+\sum_{p\in O\cup C}\log p,\qquad
 t=s+\sum_{p\in C}(a_p-1)\log p,\qquad
 w=\sum_{p\in C}\log p .
$$
In particular $t\ge s$. We have $\max(A,B)\le 2\exp(t-k^2)$ since the product of the closed abundancies is at most 2. If the logarithm of the next event is $y$, then
$$
          |A/B-1|\le 8k e^{-y},\qquad
          \log|d|\le t-y
 \tag{2}
$$
for all sufficiently large $k$. Indeed $|\log(A/B)|\le4k e^{-y}$ by the remaining factors and $A/B\le2$. In particular $y\le t$. At an opening of log size $h$, both $s,t$ increase by $h$. At a closing of log size $x=n_p\log p$, only $t$ increases, by $x-2\log p$. Thus the elementary estimate alone permits a doubling at each of the $2k$ events.

## 2. The radical of the partial product

Assume that for each $\eta>0$ and pairwise coprime positive integers $u+v=z$,
$$
             \log z\le (1+\eta)\log\operatorname{rad}(uvz)+C_\eta ,
$$
where the radical is the product of the distinct prime divisors. Work along any sequence of odd perfect numbers with $k\to\infty$. This suffices since $L$ is bounded at fixed $k$ by the classical estimate. Take $\eta=\eta_k\to0$ sufficiently slowly that $C_\eta\le k$ and $\eta\ge1/k$, possible by using successively smaller fixed positive values. All subsequent small errors are uniform along this sequence unless a subsequence is explicitly chosen.

Every prime factor of a closed $S_p$ divides $2N$ and is less than $p^{n_p}$, so is 2 or has already opened. Thus
$$
            \log\operatorname{rad}(AB)\le 2s-w+\log2.
$$
Here we allowed the full product of $p-1$ over open primes in addition to all opened labels. Divide $A,B,d$ by their common gcd and apply $abc$ with the appropriate sign. Subtracting the log of the reduced absolute difference yields
$$
      \log\frac{\max(A,B)}{|d|}
           \le (1+\eta)\log\operatorname{rad}(AB)+\eta\log|d|+C_\eta.
$$
By (2) it follows that every next event satisfies
$$
                  y\le 2s-w+\eta t+o(s).
 \tag{3}
$$
Individually, from $1+(p-1)S_p=p^{n_p}$, at any closing with $l=\log p$ and $x=n_p l$,
$$
     \log\operatorname{rad}(S_p)\ge \frac{x-C_\eta}{1+\eta}-2l,
     \qquad x-2l\le (1+o(1))s .
 \tag{4}
$$
Indeed every odd prime factor has already opened and $l\le s$.

Let $F=s+\eta t$. A closing increases $F$ by at most $(1+o(1))\eta s$. At an opening of log size $h$, (3) gives
$$
       h\le 2F-w-\eta t+o(s),\qquad
       F_{\rm new}=F+(1+\eta)h\le(3+o(1))F .
$$
Initially $F\le2k^2$ for large $k$ and finally $F\ge\eta L$. This already proves $\log L\le k\log3+o(k)$. Call an opening regular if $h\ge1.99 F$ and let $J$ be the number of irregular openings. Each irregular opening has growth factor at most $2.99+o(1)$, so
$$
             \log L\le k\log3-J\log(3/2.99)+o(k).
 \tag{5}
$$
At every regular opening, $w+\eta t\le0.01F+o(s)$ by (3). Since $F=s+\eta t$, this gives, for all sufficiently large $k$,
$$
          1.99s\le h\le2.011s,\qquad w+\eta t\le0.0102s .
 \tag{6}
$$
Indeed $0.99\eta t+w\le0.01s+o(s)$. We will show that $J\ge0.019 k$ for large $k$.

## 3. What one closing costs between two large openings

Index the openings by $i=1,\ldots,k$. For $i<k$ let $n_i^*$ be the number of closings strictly between openings $i$ and $i+1$. Call the interval regular if both openings are regular. Use $s,t,w$ for the values just before opening $i$, and $s',t'$ for those just before opening $i+1$. Set $z=t/s$, $z'=t'/s'$.

In a regular interval write $q$ for the first opening prime, $h=\log q$ and $h'$ for the log size of the next opening. Then
$$
       1.99s\le h\le2.011s,\quad 2.99s\le s'\le3.011s,\quad h'\ge5.95s.
 \tag{7}
$$
The sum of the base logarithms of all primes closed by the end of the interval is at most $0.0102s'<0.031s$ by the second opening in (6). In particular any intervening closing of log size $x=n_p\log p$ has
$$
          \log p\le0.031s,\qquad 1.99s\le x\le3.075s ,
 \tag{8}
$$
by ordering and (4), taking the upper bound on $x-2\log p$ there to be $1.0005s'$.

We give a second constraint when there is exactly one closing. Use $A_1,B_1,d_1$ immediately after opening $q$, and $A_2,B_2,d_2$ after the closing of $p$. Write $X=p^{n_p}$. From (1),
$$
                  p(p-1)d_2=d_1 X+B_1 .
 \tag{9}
$$
Every prime dividing $S_p$ at an open label divides $B_1$ and $X-1$. Hence it divides
$$
            p(p-1)d_2-d_1=d_1(X-1)+B_1 .
$$
This integer is nonzero. If it vanished, $A_1/B_1=(X-2)/(X-1)$ would have negative 2-adic valuation, impossible with $p$ open. The total log of all other distinct prime factors of $S_p$ is at most $w+\log2$, from the closed labels and the prime 2. Thus (4) gives
$$
 x\le\max(\log|d_1|,\log|d_2|)+4\log p+w+o(s)
       \le\max(\log|d_1|,\log|d_2|)+0.13s
$$
since $\log p+w<0.031s$. Applying (2) on both sides of the closing,
$$
              x\le\max(t+h-x,\ t+h+x-h')+0.13s .
 \tag{10}
$$

## 4. Forcing adjacent intervals

Call a regular interval special if it has exactly one closing and $z\le2.45$. We will show that special intervals cannot occur three times in succession. First we give a bound forcing such a succession if $J$ is too small.

Use $V(z)=\log\max(2.16,z)$ and charge each interval
$$
                \Delta=V(z')-V(z)-0.525(n_i^*-1).
 \tag{11}
$$
For every interval, regular or otherwise, (4) gives $z'\le z+1.001 n_i^*$ because an opening alone sends the ratio to $(t+h)/(s+h)\le t/s$. Thus $\Delta\le0.525$ always, using $\log(1+1.001n/2.16)\le1.001n/2.16$. If $n_i^*\ge3$ this already gives $\Delta\le-0.07$ since
$\log(1+1.001 n/2.16)-0.525(n-1)$ is decreasing there and is below $-0.17$ at 3.

Here are the sharper bounds in regular intervals.

* **No closing.** We must have $t+h\ge h'$, so $z\ge3.939$. Thus $z'\le(z+2.011)/2.99$ and $V(z')-V(z)\le\log(2.16/3.939)<-0.60$. This gives $\Delta\le-0.07$.
* **Two closings.** We have $z'\le(z+2.011)/2.99+2.002$. The resulting upper bound for $V(z')-V(z)$ is maximized at $z=2.16$, giving at most $\log((4.171/2.99+2.002)/2.16)<0.453$. Again $\Delta\le-0.07$.
* **One closing.** If $z<3.809$, (7) and (10) require $2x\le t+h+0.13s$ and hence
$$
       x/s\le(z+2.141)/2,\qquad
       z'\le(1.5z+3.082)/2.99.
 \tag{12}
$$
This gives $\Delta\le0$, and for $z>2.45$ gives $\Delta\le-0.07$ since $(1.5+3.082/2.45)/2.99<e^{-0.07}$ and $2.16/2.45<e^{-0.07}$. If $z\ge3.809$, use $z'\le(z+2.011+3.075)/2.99$ from (8), which gives $\Delta\le-0.07$ as well.

Consequently the charge is nonpositive on special intervals, at most $-0.07$ on every other regular interval, and at most $0.525$ on irregular intervals. There are at most $2J$ irregular intervals. The sum of the changes in $V$ is nonnegative since initially $z=1$. Also $\sum_{i<k}n_i^*\le k$, so $\sum_{i<k}\Delta\ge-0.525$.

If no three successive intervals are special, at least $\lfloor(k-1)/3\rfloor$ intervals are not special. Therefore
$$
        -0.525\le -0.07\lfloor(k-1)/3\rfloor+ (0.525+0.07)\,2J,
$$
giving $J\ge0.019 k$ for all sufficiently large $k$.

## 5. Exact division in special intervals

Work in a special interval. Its closing output $S_p$ has log radical at least $1.9s$ by (4) and (8). Before opening $q$ all opened bases together had log sum at most $s$. There is no intervening opening. Thus $q\mid S_p$ for sufficiently large $k$. Put
$$
                         X=p^{n_p}=Dq+1 .
$$
Here $D$ is an even positive integer divisible by $p-1$ since $q\mid S_p$. Also $\log D\le x-h\le0.306s$ by (7) and (12).

Take $A,B,d$ from (1) just before the interval. Since $t\le2.45s$, (2) gives $\log |d|\le0.46s$. Just after the closing the ratio is
$$
       \frac{A_2}{B_2}
         =\frac{A(q-1)(Dq+1)}{B D q^2}
         =1+\frac{f}{B D q^2},\qquad
              f=dDq^2-A((D-1)q+1).
 \tag{13}
$$
It is not 1 since a further opening remains. The logarithm of the denominator displayed on the right is at most $(2.45+0.306+2\cdot2.011)s=6.778s$, whereas $h'\ge5.95s$. The first inequality of (2) gives $\log|f|\le0.84s$ for all sufficiently large $k$.

Exact division now gives
$$
  f(D-1)^2-dD
    =((D-1)q+1)\big(dD((D-1)q-1)-A(D-1)^2\big).
$$
The absolute value of the left side is at most $\exp(1.46s)$ for large $k$, and the first factor on the right is at least $q\ge\exp(1.99s)$. Therefore
$$
          f(D-1)^2=dD,\qquad
          \frac{B}{d}=\frac{D(D-1)(q-1)-1}{(D-1)^2}.
 \tag{14}
$$

For a ratio $A/B\ne1$ the quantity $B/d$ depends only on the ratio. By (13)–(14) immediately after this closing it becomes
$$
            \frac{B_2}{d_2}=\frac{BDq^2}{f}
                 =q^2\big(D(D-1)(q-1)-1\big),
$$
an integer. If the next interval is also special, its initial $B/d$ is therefore integral. Applying the second equality of (14) **in that next interval** forces $D-1$ to divide 1, so $D=2$. Since $p-1\mid D$ and $p$ is odd, its closing prime must be 3.

Three consecutive special intervals would thus close the prime 3 twice, which is impossible. Section 4 therefore gives $J\ge0.019 k$ eventually. By (5),
$$
 \limsup_{k\to\infty} L^{1/k}
               \le 3(2.99/3)^{0.019}<2.9999
$$
on any unbounded sequence of candidates. This proves the theorem.

## 6. A general denominator estimate and the Ore application

**Theorem 2.** Under the same integer $abc$ hypothesis, for any odd $N>1$ write $\sigma(N)/N=U/D_0$ in lowest terms. Then
$$
              \log N\ll (1+\log D_0)\,2.9999^{\omega(N)} .
$$
In particular **every odd harmonic number** satisfies $\log N\ll 2.9999^{\omega(N)}$, with no condition on its divisor count modulo 4.

Here are all changes needed in the argument. Replace the initial multiplier 2 in $A$ by $U$ and put a multiplier $D_0$ in $B$. The initial ratio is now $\rho=U/D_0$. It ends at 1 as before. With any open prime, its 2-adic valuation is strictly positive since $v_2(\rho)$ is the sum of all $v_2(S_p)$, and open factors $p-1$ contribute positively. At a proper closed subset with no open prime, strict inequality follows from the omitted abundancies.

Initialize $s$ and $t$ at $s_0=(k+2)^2(1+\log U)$ instead of $k^2$. The bound on $\max(A,B)$ is now $U\exp(t-s_0)$ since the closed abundancies have product at most $\rho$. The tail gives $|\log(A/B)|\le4ke^{-y}$ as before, whence $|A/B-1|\le4k\rho e^{-y}$ since $A/B\le\rho$. In particular $\log|d|\le t-y$ remains valid since $s_0\ge2\log U+\log(4k)$. Even without $abc$ this bounds $L$ by $4^ks_0$ for any fixed $k$.

Every prime divisor of a closed output is now an opened label or a divisor of $U$. Thus the bound on $\log\operatorname{rad}(AB)$ needs at most $2\log U$ in addition to $2s-w$, allowing for $D_0$ as well. In (4), (9)–(10) and the proof that $q\mid S_p$ allow an additional $\log U$ for outside primes. All these costs are $o(s)$ uniformly. In particular (9) itself is unchanged and the estimate preceding (10) has the same margin, since $4\log p+w<0.124s$. In (13) the tail estimate for $|f|$ incurs an extra $O(\log U)$ in logarithm, again $o(s)$. All decimal bounds used for sufficiently large $k$ remain valid.

In (5) the left side becomes $\log(L/(1+\log U))$ after accounting for the initial $F$. Hence for $c_1=2.99985>3(2.99/3)^{0.019}$ we have
$$
                      L\ll c_1^k(1+\log U).
$$
Now $U\le D_0(1+L)$ by the harmonic sum over the integers through $N$. For $Z=L/(1+\log D_0)$ this gives $Z\ll c_1^k(1+\log(1+Z))$. Using $1+\log(1+Z)\ll 1+\sqrt Z$ first gives $\log(1+Z)=O(k+1)$, and substituting back gives $Z\ll(k+1)c_1^k$. This proves the general bound.

For harmonic $N$, the integer $N\tau(N)/\sigma(N)$ gives $U\mid\tau(N)$. Thus $\log U\le k\log(1+L/\log3)$. Substitution directly in the bound with $c_1$ gives $\log(1+L)=O(k+1)$ by the same square-root estimate and then $L\ll (k+1)^2c_1^k$, proving the assertion.

## 7. Limits of the conclusion

The argument uses only two applications of the integer $abc$ hypothesis, both in Section 2. The strict improvement over 3 is asymptotic and does not provide a numerical threshold. The proof still permits an unbounded number of distinct primes. It gives no finiteness for unrestricted odd perfect or odd harmonic numbers. This is an AI-assisted research draft without formal verification, peer review or a claim of priority.
