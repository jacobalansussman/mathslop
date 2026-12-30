# How much weight must a sparse set of primes send outside?

**Jacob Sussman** · AI-assisted proof draft for review

A product of a few full prime powers in a hypothetical odd perfect number may receive many prime factors from the rest of the number. How much must it send back? We give a lower bound depending on how large the prime bases can be. We then transfer it to the supplier walk, including intermediate distributions between log size and stationary visits.

The counting statement below is unconditional. Its implications for odd squares and visits are **conditional** on specified integer $abc$ inequalities. No general incompatibility or priority claim is intended.

## 1. A bound on the numerator

Let $Y>1$ be odd. Use natural logarithms and set
$$
 h=\log Y,\quad k=\omega(Y),\quad P=\max_{p\mid Y}p,\quad
 S_p=\sigma(p^{a_p}),\quad a_p=v_p(Y),\quad n_p=a_p+1,\quad h_p=a_p\log p,\quad
 B(Y)=\log\frac{\sigma(Y)}{\gcd(Y,\sigma(Y))}.
$$
Indices of components are primes. Let $B(1)=0$. Write
$$
 D_Y(z)=B(Y)+\sum_{p\mid Y}(z h_p-\log\operatorname{rad} S_p)_+,
                   \qquad w_+=\max(w,0).
$$
For each fixed $C>0$ put $r=\max(1,\lfloor 2C\rfloor)$.

**Theorem 1.** There is $\eta(C)>0$ such that as $h\to\infty$, uniformly when
$$
              P\le h^C,\qquad k\le h^{1/2+\eta(C)},                         \tag{1}
$$
we have for $0<z\le1$, with $c_r(z)=z^r/(1+z+\cdots+z^{r-1})$,
$$
                  \boxed{\ D_Y(z)\ge (c_r(z)-o(1))h.\ }                     \tag{2}
$$

**Conditional corollary.** Suppose for a fixed $0<z<1$ that
$$
        z n\log p\le\log\operatorname{rad}\big(p(p^n-1)\big)+O_z(1)
                     \quad(p\text{ prime},\ n\ge2).                       \tag{3}
$$
Then, as $h\to\infty$ subject to $P\le h^C$ and $k\le h^{1/2+\eta(C)}$,
$$
                  \boxed{\ B(Y)\ge(c-o(1))h,\qquad c=c_r(z).\ }             \tag{4}
$$
Indeed $p^{a_p+1}-1=(p-1)S_p$, so each radical deficit in (2) is $O_z(1)+2\log p$ at most. We take $\eta(C)<1/10$. These costs sum to $o(h)$ by (1).

The weak input (W) from [Descent](Descent.md) gives $c=1/(2^{r+1}-2)$. Under ordinary integer $abc$ we have (3) for each fixed $z<1$, by taking the coprime triple $1+(p^n-1)=p^n$ with exponent $1/z$. Taking the limit after the estimate for each fixed $z$ gives $c=1/r$. See [Sutherland's report on the Lean development](https://math.mit.edu/~drew/abc/), in particular **abc.variants.lt_constant_mul**. This note does not rely on any interchange of a variable exponent and a nonuniform error. We have not replayed that development.

For an odd square $Y$ with $\sigma(Y)/Y=A/D$ in lowest terms and $1<A/D<2$, consider the [feedback test](../19-Feedback/Feedback.md)
$$
        R(Y)=\frac{\log D\,\log A}{\log(A/D)\log Y}.
$$
Since $\log D=B(Y)-\log(A/D)$, under (1) and (3) we get
$$
                    R(Y)\ge (c^2/\log 2-o(1))h .                           \tag{5}
$$
In particular this range cannot give arbitrarily large squares of bounded score under either input. No condition on $\gcd(A,Y)$ is needed here.

## 2. Proof of Theorem 1

Here are the changes to [Descent, Sections 2–4](Descent.md). Choose a fixed $0<\alpha<1/10$ so small that
$$
       2C+\alpha-(2-2\alpha)<(r-1)(1-2\alpha).                            \tag{6}
$$
This is possible since $2C<r+1$. Set $K=\sqrt{h/\log h}$, $L=\log K$, $A_0=\max(2,2C+\alpha)$, $\theta=\min(\alpha,2^{-600 A_0})$, $u=\theta/100$, $\eta(C)=u/4$. Then $P\le K^{2C+\alpha}$ and $\log\operatorname{rad}Y\le k C\log h\le K^{1+u}$ eventually.

Keep one copy per occupied pair after trimming columns to capacity. Discard orders below $K^{1-\alpha}$, targets below $K^{2-2\alpha}$ and outgoing arrows where $h_p<K^{1-5u}$ or $n_p>K^{1+6u}$. The first two discards together cost $O(K^{2+u-\alpha+o(1)})$ in log weight by the same two counts. For each order $d\mid n_p$ the targets divide $p^d-1$, and for $d\ge K^{1-\alpha}$ there are at most $K^{1-\alpha}$ targets below $K^{2-2\alpha}$ since they are $1\bmod d$. As $n_p\le2h$, we have $\tau(n_p)=K^{o(1)}$. The other costs are $O(h K^{-4u})$ as in Section 3 there. No upper-tail deletion is needed.

For a remaining path $x\to p\to q$, call it bad if $p\le q K^{1-2\alpha}$. At fixed endpoints, with orders $d=\operatorname{ord}_p(x)$ and $e=\operatorname{ord}_q(p)$, this puts $p=1+d j$ in a progression of length at most $q K^{-\alpha}$. The subgroup of order $e$ has size between $K^{1-\alpha}$ and $K^{1+6u}$. Since $q\in[K^{2-2\alpha},K^{A_0}]$, [the exponential sum bound](Descent.md#2-a-bound-for-the-number-of-possible-middle-primes) still applies with $A_0$ in place of $A$. Its progression bound is
$$
        e\left(K^{-\alpha}+O(K^{-\theta}\log q)\right).
$$
As before, $q\mid d$ is impossible and there are at most $K^{o(1)}$ order pairs at fixed endpoints. This leaves at most $K^{1-50u}$ middle primes, so the sum of $\log p\log q/h_p$ over all bad paths is $O(h K^{-40u})$.

In the iteration of [Descent, Section 4](Descent.md#4-the-descent) each new endpoint now drops by more than $1-2\alpha$ in base-$K$ logarithm. The first endpoint is at most $2C+\alpha$ on this scale and every endpoint is at least $2-2\alpha$. By (6) no path survives $r-1$ extensions. When $r=1$ there is no initial arrow. With $E_0=D_Y(z)+o(h)$ the recurrence is $F_0\ge zh-E_0$, $F_{j+1}\ge zF_j-E_0$. Hence
$$
             0=F_{r-1}\ge z^r h-(1+z+\cdots+z^{r-1}) E_0 .
$$
This proves (2).

## 3. An averaged numerator bound for stationary visits

Let $N$ be odd perfect and $H=\log N$. As in [Feedback](../19-Feedback/Feedback.md) put
$$
 M_{ij}=v_i(S_j)\log i,\qquad h_i=a_i\log i,\qquad
 b_i=\log S_i-h_i,\qquad B_0=\log2.
$$
Here indices are prime factors of $N$, with exponents in $N$. There is one prime $E$ of odd exponent. Row sums of $M$ are $h_i$, column sums are $h_j+b_j-B_0{\bf1}_{j=E}$ and $\sum_i b_i=B_0$. The supplier walk has transition probabilities $M_{ij}/h_i$. Write $\pi$ for its stationary law and $r_i=\pi_i/h_i$. A proper closed nonempty set would give a product of full components dividing its own divisor sum while its abundancy is strictly between one and two. Thus the walk is irreducible and $\pi_i>0$.

For any $t>0$ put
$$
 g_i=\min(t,r_i),\qquad Z=\sum_i h_i g_i,\qquad S=Z/t,\qquad
 \mu_i=h_i g_i/Z.
$$
When $t\le\min_i r_i$, this is log size $\mu_i=h_i/H$ with $S=H$. When $t=\max_i r_i$ this is $\pi$ with $S=1/\max_i r_i$. For $0<u<t$ set $U_u=\{i:r_i>u\}$ and $Y_u=\prod_{i\in U_u}i^{a_i}$. Full and empty sets are allowed.

**Lemma 2 (unconditional).**
$$
       \frac1Z\int_0^t B(Y_u)\,du
                  \le \frac{B_0}S+\sqrt{\frac{B_0}{2S}}.           \tag{7}
$$

**Proof.** The stationary flows $r_i M_{ij}$ have both margins $\pi$. Equate their two sums across the cut $U=U_u$ and subtract the corresponding constant-density terms to get
$$
 \sum_{i\in U,j\notin U} M_{ij}(r_i-u)
 +\sum_{i\notin U,j\in U} M_{ij}(u-r_i)
   =u\left(\sum_{i\in U} b_i-B_0{\bf1}_{E\in U}\right).
$$
Integrate against $du/u$ up to $t$. On a crossing interval with $g_j>g_i$, we have $r_i=g_i$ and $1/u\ge1/g_j$. In the reverse case $r_i\ge g_i$ and $1/u\ge1/g_i$. Thus
$$
 \sum_{ij} M_{ij}\frac{(g_j-g_i)^2}{2\max(g_i,g_j)}
       \le D_*=\sum_j b_jg_j-B_0g_E
       \le \min(B_0(t-g_E),Z),
$$
using $b_j\le h_j$. Write $A_*=\sum_{ij} M_{ij}(g_j-g_i)_+$. Then $\sum M_{ij}(g_j-g_i)=D_*$ by the margins. The total absolute variation is $2A_*-D_*$, and $\sum M_{ij}\max(g_i,g_j)=Z+A_*$. By Cauchy–Schwarz,
$$
                (2A_*-D_*)^2\le 2D_*(Z+A_*).
$$
Consequently $A_*\le D_*+\sqrt{D_*Z/2}$. Indeed substituting this upper bound in the left side minus the right gives $D_*(\sqrt{2D_* Z}-D_*)\ge0$, and the difference increases beyond it.

All internal deliveries are within capacity because $\sigma(Y_u)$ divides $2N$. Thus $B(Y_u)$ is exactly $\sum_{i\notin U,j\in U}M_{ij}+B_0{\bf1}_{E\in U}$. Integrating against $du$ gives
$$
 \int_0^t B(Y_u)\,du=B_0 g_E+A_*\le B_0 t+\sqrt{B_0 tZ/2}.
$$
Division by $Z$ proves (7).

The capped distribution is also approximately stationary. Write $P_{ij}=M_{ij}/h_i$ here. Then
$$
           \|\mu P-\mu\|_{\rm TV}\le B_0/S.                                 \tag{8}
$$
Indeed if $r_j\le t$ then $\sum_i g_i M_{ij}\le\sum_i r_i M_{ij}=h_jg_j$. If $r_j>t$, the column sum gives $\sum_i g_i M_{ij}\le h_jg_j+t b_j$. Summing just the positive differences and dividing by $Z$ proves (8).

## 4. How often the walk enters a sparse set

**Theorem 3.** Fix $C>0$ and let $r,c$ correspond to $C$ and the chosen input in Section 1. Assume (3) or ordinary integer $abc$, respectively. There exists $\eta_1(C)>0$ such that, as $S\to\infty$, for every set $F$ of prime divisors with
$$
              |F|\le S^{1/2+\eta_1(C)},\qquad p\le S^C\quad(p\in F),
$$
we have for a single step of the supplier walk starting from $\mu$
$$
 \boxed{\displaystyle
     \Pr_\mu(X_0\notin F,\ X_1\in F)\ \ge\ c\mu(F)-o(1),
               \qquad\mu(F)\le\frac{1}{1+c}+o(1).}                         \tag{9}
$$
Neither the largest prime nor the number of primes **outside** $F$ is restricted. The same estimates hold if $F$ is chosen after seeing all the weights. At saturation, a step starting outside $F$ and remaining outside has probability $o(1)$. By (8), the probability of a step leaving $F$ also satisfies the lower bound.

For example under integer $abc$ the limiting upper bounds are $1/2$ when $C<1$, $2/3$ when $1\le C<3/2$ and $3/4$ when $3/2\le C<2$. This applies to log size at $S=\log N$. For the actual stationary law it applies when $S=1/\max_i(\pi_i/h_i)$ tends to infinity. This proviso is material. A positive stationary share at a component of bounded height need not satisfy it.

**Proof.** Choose $C'>C$ so close that the integer $r$ stays the same. Let $\eta_1(C)=\eta(C')/2$. Choose $\beta<1$ with
$$
            \beta>\max\left(\frac C{C'},\
              \frac{1/2+\eta_1(C)}{1/2+\eta(C')}\right).
$$
At each level set $V_u=F\cap U_u$, $W_u=\prod_{i\in V_u}i^{a_i}$. Whenever $\log W_u\ge S^\beta$, the prime bounds for (4) hold with $C'$. On the other levels $\int\log W_u\,du$ costs at most $t S^\beta=o(Z)$. Since the full integral of $\log W_u$ is $Z\mu(F)$, this gives
$$
        \int_0^t B(W_u)\,du\ge c Z\mu(F)-o(Z).
$$
For the upper bound apply the same cut formula used in Lemma 2 to $V_u$. If $j\in F$ and $i\notin F$, the integrated coefficient of $M_{ij}$ is $g_j\le g_i+(g_j-g_i)_+$. If $j,i\in F$ it is $(g_j-g_i)_+$. The Euler term costs at most $B_0 g_E$. Therefore
$$
       \int_0^t B(W_u)\,du
       \le \sum_{i\notin F,j\in F}g_i M_{ij}+A_*+B_0 g_E
       = Z\Pr_\mu(X_0\notin F,\ X_1\in F)+o(Z)
$$
by (7). This proves the first assertion of (9). The probability is at most $1-\mu(F)$, proving the second and the saturation statement.

## 5. Checks and limitations

The [finite checks](source/VisitBounds-source/verify.py) exercise the descent recurrence and the cut integrals with rational arithmetic, including ties and merging paths on test systems. The run covers 2,520 descent trials and 5,418 subset tests at 301 density caps. For the integrals we use synthetic stationary flows with the specified margins. These tests do not exhibit an odd perfect number or certify an external theorem.

A sparse set can still have substantial weight. The lower bound in (5) addresses only squares meeting (1). The other squares in the feedback argument, and distributions dispersed beyond the size range in (9), remain unresolved. Neither measure has been proved to rule out all odd perfect numbers.
