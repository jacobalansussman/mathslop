# A two-step order test for dispersed mass

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

Suppose $p$ supplies $q$ in the divisor-sum graph of an odd perfect number. The order $D=\operatorname{ord}_q(p)$ divides $q-1$. If a prime $\ell$ divides both $D$ and the next length $a_q+1$, then **$q$ has to supply $\ell$**. We can estimate how often this happens using the exponent distribution alone, without knowing which prime supplies which. This gives a restriction on globally distributed candidates even when no single prime receives a large share of the mass.

For example, let $m$ be the mass of the components whose lengths are divisible by at least two of $3,5,7$. For either logarithmic or stationary mass, if the largest share tends to zero and $a_3+a_5+a_7$ stays bounded, then
$$
                        m\le 15/23+o(1).
$$
If $m$ stays strictly above this threshold, we quantify the necessary growth of exponents at $3,5,7$ and the heights of the primes supplying them. There is no assumption on the other exponents in this test. Section 7 gives a separate obstruction for the pair of lengths $3,5$ when the total number of copies at other lengths is negligible. These are necessary conditions. Whether every candidate must trigger such a test is unresolved.

## 1. The two laws of a delivery

Write $N=\prod_p p^{a_p}$, $\sigma(N)=2N$, with odd $N$. All indices range over prime factors unless specified. Use $a_\ell=0$ and zero weight for an absent prime. Put
$$
 n_p=a_p+1,\quad s_p=G_{n_p}(p)=1+p+\cdots+p^{n_p-1},
 \, m_{pq}=v_q(s_p),\, h_p=a_p\log p,\, H=\log N,\, B=\log 2 .
$$
The log weight is $\nu_p=h_p/H$. The supplier walk has transition probabilities $P_{qp}=m_{pq}/a_q$ since $\sum_p m_{pq}=a_q$. Write $\pi$ for its stationary law. The walk is irreducible. A nonempty proper closed set would give a product $A$ of components with $A\mid \sigma(A)$ and $1<\sigma(A)/A<2$.

We use either $\mu=\nu$ or $\mu=\pi$ and a joint probability of a delivery $p\to q$,
$$
 J_{pq}=\mu_q P_{qp},\qquad
 W_{pq}=\frac{m_{pq}\log q}{h_p}.
$$
In both cases the **target** has law $\mu$. For $\nu$, $J_{pq}=\nu_p W_{pq}$ exactly, even though the rows of $W$ need not sum to one. For $\pi$, the source also has law $\pi$ and $K_{pq}=J_{pq}/\pi_p$ is the reversed walk. For every set $T$ of targets,
$$
                |K_p(T)-W_p(T)|\le B/h_p.                         \tag{1}
$$

Here is a short proof of the stationary estimate. Put $r_p=\pi_p/h_p$, $b_p=\log(s_p/p^{a_p})$ and $M_{qp}=m_{pq}\log q$. Its row sums are $h_q$ and its column sums $h_p+b_p-B{\bf1}_{p=E}$, where $E$ is the source of the unique factor $2$. We have $\sum b_p=B$ and $\sum_q M_{qp}r_q=h_pr_p$. Equating stationary flows across $U=\{p:r_p>u\}$ and subtracting the constant density $u$ gives
$$
 \sum_{q\in U,p\notin U} M_{qp}(r_q-u)
 +\sum_{q\notin U,p\in U} M_{qp}(u-r_q)
 =u\left(\sum_{q\in U}b_q-B{\bf1}_{E\in U}\right)\le Bu .
$$
At $u=r_p$ the first sum bounds the positive discrepancies in column $p$. Taking $u\uparrow r_p$ bounds the negative discrepancies in that column by the second sum. Divide each bound by $h_pr_p$ to obtain (1).

## 2. A divisor law with an explicit error

For each $p$ draw an ideal order $D_p$ with law
$$
 L_p(d)=\frac{\varphi(d)}{a_p}\qquad (d\mid n_p,\ d>1).
$$
Equivalently $D_p=n_p/\gcd(n_p,U)$ with $U$ uniform on $1,\ldots,n_p-1$. Let $\tau$ count divisors and put
$$
 e_p=\min\left(1,\frac{2B+\log n_p+2(\tau(n_p)-1)/(p-1)}{h_p}\right),
 \qquad \epsilon_\mu=\sum_p\mu_p e_p .
$$
For any row-dependent sets of orders $F_p$,
$$
 \Pr_J(\operatorname{ord}_q(p)\in F_p)
     \ \ge\ \sum_p\mu_p L_p(F_p)-\epsilon_\mu.                     \tag{2}
$$
For $\pi$, the rowwise total variation distance between the actual order under $K_p$ and $L_p$ is at most $e_p$. The actual order can be one.

**Proof.** Fix $p$ and abbreviate $n=n_p$. Allocate each prime copy in $G_n(p)=\prod_{d\mid n,d>1}\Phi_d(p)$ to the label $d$ of its cyclotomic factor. By Möbius inversion,
$$
 |\log\Phi_d(p)-\varphi(d)\log p|
 \le\sum_{j\ge1}-\log(1-p^{-j})
 \le \frac{p}{(p-1)^2}\le\frac{2}{p-1}.
$$
Removing the factor $2$ costs at most $B$. For any odd $q$ dividing the output, let $r=\operatorname{ord}_q(p)$. Only multiples of $r$ can contribute copies of $q$. When $r>1$, all copies from $p^r-1$ have label $r$. The remaining copies number $v_q(n/r)=v_q(n)$ by lifting the exponent. When $r=1$, exactly $v_q(n)$ copies occur in the geometric sum. Thus relabeling by actual orders moves at most $\sum_{q\mid n}v_q(n)\log q=\log n$ in log weight. Dividing by $h_p$ proves the one-sided row bound for $W$. For $K$ use (1) as well. Deficits are always at most one, so the truncation is valid. Summing proves (2).

Since $\tau(n)\le2\sqrt n$, $e_p\to0$ uniformly as $h_p\to\infty$. Along any sequence with $\mu_*=\max_p\mu_p\to0$, each fixed bounded-height range has vanishing mass, giving $\epsilon_\mu=o(1)$. For $\nu$ it even suffices that $H\to\infty$.

## 3. Force the second delivery

Fix any finite set $S$ of odd primes. Write $s(x)=\{\ell\in S:\ell\mid x\}$. Compute two distributions on subsets of $S$ from the weighted lengths,
$$
 \rho(A)=\sum_p\mu_p L_p\{d:s(d)=A\},\qquad
 \lambda(C)=\sum_{q:s(n_q)=C}\mu_q .
$$
For families $\mathcal U,\mathcal V$ of subsets say that they cross-intersect when $A\cap C\ne\varnothing$ for **every** $A\in\mathcal U,C\in\mathcal V$. Define
$$
 \Delta_S=\max_{\mathcal U,\mathcal V\ {\rm cross\text{-}intersecting}}
      [\rho(\mathcal U)+\lambda(\mathcal V)-1]_+,\qquad
 c=[\Delta_S-\epsilon_\mu]_+ .
$$
The maximum includes the empty family. One can enumerate $\mathcal U$ alone and include in $\mathcal V$ all sets meeting every member. This is the Hall deficiency for matching ideal orders to next lengths with disjoint sets of prime factors in $S$.

Let $C_S$ consist of the primes $q$ with $\gcd(q-1,n_q)$ divisible by some $\ell\in S$. Put $k_S=\sum_{\ell\in S} a_\ell$ and write $T_\mu(k)$ for the sum of the $k$ largest weights, padded by zeros. Then
$$
 \boxed{c\ \le\ \mu(C_S)\ \le\ T_\mu(k_S)\ \le\ k_S\mu_* .}         \tag{3}
$$
Moreover, for every $Y>0$,
$$
 \boxed{\mu(C_S\cap\{q:h_q\le Y\})\le Y R_S,\qquad
 R_S=\sum_{\ell\in S}\frac{\mu_\ell}{\log\ell-b},\quad
 b=\begin{cases}0&\mu=\nu,\\B&\mu=\pi.\end{cases}}                  \tag{4}
$$

**Proof.** For a cross-intersecting pair, the union bound and (2) force both $s(\operatorname{ord}_q(p))\in\mathcal U$ and $s(n_q)\in\mathcal V$ with probability at least $\rho(\mathcal U)+\lambda(\mathcal V)-1-\epsilon_\mu$. The common prime divides $q-1$ and $n_q$, hence $q\in C_S$. Each such $q$ supplies some $\ell\in S$ since $G_{n_q}(q)\equiv n_q\pmod\ell$. At most $k_S$ distinct sources can do so by the exact copy equations. This proves (3).

Assign each $q\in C_S$ to one witnessing $\ell$. The delivery $q\to\ell$ has $J_{q\ell}\ge\mu_q(\log\ell-b)/h_q$ by (1) or the log formula. Sum over the assigned $q$ using the target marginal $\mu_\ell$. This gives (4) and in fact
$$
                         \sum_{q\in C_S}\mu_q/h_q\le R_S .
$$

Thus when $c>0$, at least $c/2$ of the mass lies on sources of height greater than $c/(2R_S)$ delivering to $S$. Simultaneously $k_S\ge c/\mu_*$. For logarithmic weights, writing $h_*=\max h_p$, (3) gives
$$
                h_*^2 \ge \frac{cH}{\sum_{\ell\in S}1/\log\ell}.
$$
This conclusion uses neither a dominant target nor bounded exponents. It depends on the observed length distribution through $c$.

## 4. Three examples

* **One prime.** Take $S=\{\ell\}$. On rows with $\ell\mid n_p$, the ideal order is divisible by $\ell$ with probability at least $1-1/\ell$ by counting the uniform residues in Section 2. Thus $(2-1/\ell)\mu\{\ell\mid n_p\}\le1+T_\mu(a_\ell)+\epsilon_\mu$. For lengths that are positive powers of $\ell$, the ideal probability is one, giving $2\mu\{n_p=\ell^j,\ j\ge1\}\le1+T_\mu(a_\ell)+\epsilon_\mu$.
* **Joint test.** Let $S=\{3,5,7\}$ and take both families to consist of subsets with at least two members. For any length containing two indicated primes, the probability of retaining both in $D_p$ is at least $(1-1/3)(1-1/5)=8/15$. Indeed a uniform residue modulo $n_p$ coprime to those two primes suffices, and excluding zero only increases the probability. Therefore $\Delta_S\ge (23m/15-1)_+$, proving the opening assertion by (3). More generally any two families requiring respectively $u,v$ members with $u+v>|S|$ cross-intersect.
* **A separation of tests.** Consider a synthetic weighted histogram with masses $26/100$ each on lengths $15,21,35$ and $22/100$ on length $11$. All three singleton deficiencies vanish even with the exact ideal probabilities. The joint deficiency is $3988/14875\approx0.2681$. This compares the information in the tests. The histogram is not an odd perfect number.

## 5. A branching consequence for the supplier walk

Let $\mathcal H$ denote Shannon entropy with natural logs, and $h_2$ the binary entropy. In the stationary walk the mean row entropies in the two directions agree, since both are the joint entropy minus the common marginal entropy. We have
$$
 \sum_q\pi_q\mathcal H(P_q)
 \ge\sum_p\pi_p\left(\mathcal H(L_p)-
 h_2(\min(e_p,1/2))-e_p\log\tau(n_p)\right).                       \tag{5}
$$
Indeed the target under $K_p$ determines the actual order, and we can couple the latter to $L_p$ by sharing their common mass. The mismatch probability is at most $e_p$. Conditional on the actual order, describing whether a mismatch occurred and, if so, the ideal order costs at most the stated entropy penalty. This proves (5). The penalty tends uniformly to zero at large heights, by the bounds in Section 2, and has vanishing mean in dispersion.

The largest ideal atom is $\varphi(n_p)/(n_p-1)$ since $\varphi(d)\le\varphi(n_p)$ for $d\mid n_p$. Consequently, if $\pi_*\to0$ and the entropy rate tends to zero, the mean of $\log((n_p-1)/\varphi(n_p))$ tends to zero. For any fixed $L$, the mass on composite lengths with least prime divisor at most $L$ vanishes. Indeed writing $n=\ell k$ with least prime divisor $\ell\le L$ and $k\ge\ell$ gives $\varphi(n)/(n-1)\le\ell/(\ell+1)\le L/(L+1)$. In particular, for bounded exponents almost all stationary weight must lie on prime lengths, with no fixed odd length receiving more than $1/2+o(1)$ by Section 4.

The low-entropy conclusion is conditional. The two-step bounds (2)–(4) need no entropy hypothesis. A mixture of two distinct prime lengths in equal shares, paired alternately at the level of these labels, has zero deficiency and zero ideal row entropy. Excluding such arrangements requires more arithmetic than this projection retains.

## 6. A residue obstruction to alternating two lengths

The last example evades the order test alone. A different use of the next divisor sum constrains it further. Call $q$ **split** if at least two primes supply it. Denote the stationary entropy rate by $\mathscr E=\sum_q\pi_q\mathcal H(P_q)$.

Let $u,v$ be distinct fixed odd primes with $u\not\equiv1\pmod v$. Write $A_u=\{p:n_p=u\}$, $A_v=\{p:n_p=v\}$ and $X$ for the remaining primes of $N$. Put
$$
 B_{uv}=\{p\in A_u:p\equiv1\pmod v\}.
$$
Then
$$
 \pi(B_{uv})\ge\pi(A_v)-\epsilon_\pi-\pi(X)-T_\pi(a_v).           \tag{6}
$$
Indeed almost all output of the $v$-length rows, up to the error (2), goes to primes congruent to one modulo $v$. Among $A_v$ itself, at most $a_v$ primes have that congruence, by the copy argument of Section 3.

For each $p\in B_{uv}$ choose a recipient $q(p)$ which is either outside $A_v$ or split. Such a choice is always possible. In fact
$$
                       G_u(p)\equiv u\pmod v
$$
is neither zero nor one. If all recipients belonged to $A_v$ and had unique suppliers, the odd integer $G_u(p)$ would be a product of powers $q^{v-1}$ with $q\ne v$, giving residue one by Fermat's theorem. Furthermore any recipient in $A_u$ must be either $u$ itself or congruent to one modulo $u$, by its order and the geometric sum. There are at most $1+a_u$ such targets.

For a split row $q$ with $t_q$ suppliers,
$$
 \mathcal H(P_q)\ge B\,t_q/a_q .
$$
Each multiplicity $m\ge1$ in that row contributes $m\log(a_q/m)\ge\log2$ before division by $a_q$, since $(1+1/m)^m\ge2$. Assignments to a nonsplit row come from only one prime. Consequently
$$
 \boxed{\sum_{p\in B_{uv}}\pi_p\frac{\log(q(p)/2)}{h_p}
 \le\sum_{p\in B_{uv}}\frac{\pi_{q(p)}}{a_{q(p)}}
 \le \frac{\mathscr E}{B}+\pi(X)+(1+a_u)\pi_* .}                  \tag{7}
$$
For the first inequality use (1) on the chosen edge, then divide by its multiplicity. For the second, charge split rows to entropy and the remaining rows to the two exceptional sets just identified.

Suppose $\pi_*\to0$, $\pi(X)\to0$ and $(a_u+a_v)\pi_*\to0$. By Section 4 each length has mass $1/2+o(1)$, so (6) gives $\pi(B_{uv})=1/2+o(1)$. If $\mathscr E\to0$, then for any fixed $\eta>0$ all but $o(1)$ of that mass must supply an exceptional or split prime $q(p)$ with $\log(q(p)/2)<\eta h_p$. This is a genuine size restriction even when individual weights differ widely. It does not exclude very small recipients.

**A quantitative exclusion under stronger dispersion.** Let $s$ be the number of primes of $N$. Suppose $s\to\infty$, $\pi$ approaches the uniform law on those primes in total variation and $\sum_{q\in X}a_q=o(s)$. Bounded exponents and $\pi(X)\to0$ suffice for this last condition under the stated uniformity. For fixed odd primes $\ell<k$ as the two lengths, we obtain
$$
 \boxed{\displaystyle
 \liminf\mathscr E\ \ge\
 \frac{\log 2}{2}\left(\frac1{k-1}
       +\frac{{\bf1}_{k\not\equiv1\bmod\ell}}{\ell-1}\right).}       \tag{8}
$$
For $3,5$ this is $3\log 2/8$ nats per step. No assumption on entropy is used to derive (8).

To prove it, $|X|=o(s)$ and $a_\ell+a_k=o(s)$ by the outside copy bound. Thus $\pi(X)=o(1)$ and $T_\pi(a_\ell+a_k)=o(1)$ by total variation. The singleton estimates and (6) now give $|B_{uv}|=s/2+o(s)$ whenever the ordered pair is allowed. The number of assignments going to $X$ is at most $\sum_{q\in X}a_q$, and the number going to $A_u$ is at most $(u-1)(1+a_u)$. Thus at least $s/2-o(s)$ assignments reach split rows in $A_v$. Write $z_q$ for the number assigned there, zero elsewhere. Since $0\le z_q/(v-1)\le1$, the entropy contributed by $A_v$ is at least
$$
 B\sum_q\pi_q z_q/(v-1)
       \ \ge\ \frac{B}{2(v-1)}-o(1).
$$
First use $(u,v)=(\ell,k)$. When permitted, use $(k,\ell)$ as well and add the bounds on the disjoint target classes. This proves (8). Merely requiring $\pi_*\to0$ would not justify replacing the weighted count by the ordinary count.

## 7. The pair 3 and 5 cannot even approach uniformity

There is a stronger obstruction when the two lengths are $3$ and any fixed prime $k\equiv2\pmod3$, $k>3$. Write $U$ for the uniform law on the $s$ vertices, $\delta=\|\pi-U\|_{\rm TV}$ and $X$ for vertices of neither length. Along any sequence with $s\to\infty$ and $\sum_{q\in X}a_q=o(s)$, we have
$$
                            \liminf\delta\ge 1/20 .                 \tag{9}
$$
In particular equal stationary weight per vertex is impossible in this limit, regardless of the entropy rate. This is a discrepancy from uniform counting measure. Dispersion in the weaker sense $\pi_*\to0$ remains possible under this test.

**Proof.** Write $c_p=\sum_q P_{qp}$ for the ordinary column sums. Contraction under a stochastic kernel and stationarity give
$$
 \|UP-U\|_{\rm TV}\le2\delta,\qquad
                     \frac1s\sum_p|c_p-1|\le4\delta .
$$
We have $|X|+a_3+a_k=o(s)$ by the copy hypothesis and the fixed values of the two lengths. Let $F=B_{k3}$ be the $k$-length primes congruent to one modulo three. For any prime length $v$, its possible recipients are $v$ and primes congruent to one modulo $v$. In particular at most $1+a_v$ recipients are themselves of length $v$.

First, $s(UP)(A_3)\ge |A_3|-2s\delta$. Recipients of length-three sources are in $F$ apart from at most $|X|+1+a_3+1$ exceptions, counting the possible prime $3$ separately. Each recipient contributes at most one. Thus $|F|\ge |A_3|-2s\delta-o(s)$. Second, among $A_k\setminus F$, except for the prime $3$ and at most $1+a_k$ same-class recipients, every vertex must obtain all copies from $X$. Their count is bounded by $s(UP)(X)\le |X|+2s\delta$. Hence $|F|\ge |A_k|-2s\delta-o(s)$ as well. Taking the larger bound gives
$$
                          |F|\ge (1/2-2\delta)s-o(s).
$$

Discard from $F$ the sources supplying any recipient in $X$, any recipient in $A_k$, or any recipient of length three equal to $3$ or congruent to one modulo three. This removes at most
$$
 \sum_{q\in X}a_q+(k-1)(1+a_k)+2(1+a_3)=o(s)
$$
sources by the copy equations. Every remaining $p$ has $G_k(p)\equiv k\equiv2\pmod3$ and every one of its outgoing prime copies is congruent to two modulo three. There must be an **odd** number of those copies. Each copy contributes exactly $1/2$ to $c_p$ because the target has exponent two. Consequently $|c_p-1|\ge1/2$. Summing yields $4\delta\ge(1/2)(1/2-2\delta)-o(1)$, proving (9).

## Checks

Run `python3 check.py` in this directory. The [checks](check.py) compare the order approximation against integer factorizations, enumerate the joint test on the synthetic histogram with exact rational arithmetic, and check the elementary entropy inequalities and the alternating-length residue obstruction. They test finite instances of the ingredients, without assuming an odd perfect number is available.
