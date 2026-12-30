# A denominator bound for restricted Ore numbers and nearby integers

**Jacob Sussman** · AI-assisted proof draft for review

Let $N>1$ be **any odd integer with exactly one odd exponent**. Write
$$
 a_x=v_x(N),\quad h_x=a_x\log x,\quad H=\log N,\qquad
 D=\frac{N}{\gcd(N,\sigma(N))}.
$$
Here $x$ runs over primes dividing $N$. Let $F$ be a fixed finite set of odd primes. Write $[r]_F=\prod_{q\in F}q^{v_q(r)}$, $W=\log[N]_F$. For $x\notin F$ with $a_x\ge2$ define
$$
 B_x=(a_x-2)\log x+2\min(\log x,\log H)
     =h_x-2(\log(x/H))_+ .
$$
Let $S=\sum B_x$ and $M=\max B_x$ over those components, with empty maximum zero. Put $Z=\log E$ if the unique odd exponent is one at $E$, and $Z=0$ otherwise.

**Theorem.** As $N\to\infty$,
$$
 \boxed{\lambda W+S-(\lambda-2)\min(M,Z)\le H+2\log D+o_F(H),}
 \qquad
 \lambda=\begin{cases}
 23/8& |F|=1,\\
 2+\sqrt3/2&\text{otherwise}.
 \end{cases}                                                 \tag{1}
$$
One can replace $2\log D$ by $2\log[D]_F+(\lambda-2)Z_0$, where $Z_0=Z$ if $Z>0$, $E\notin F$ and $E\nmid\sigma(N)$, and $Z_0=0$ otherwise.

In an odd perfect number $D=1$. In an odd harmonic number $\sigma(N)\mid N\tau(N)$, where $\tau$ counts divisors. The numerator of $\sigma(N)/N$ in lowest terms divides $\tau(N)$ and exceeds $D$. Thus $\log D=o(H)$. The restriction $\tau(N)\equiv2\bmod4$ forces exactly one odd exponent by $\tau(N)=\prod_x(a_x+1)$. These two classes therefore satisfy (1) with the denominator term absorbed into the error. For completeness, $\log\tau(N)=o(H)$ follows by using $a+1\le2^a\le x^{\epsilon a}$ for all sufficiently large $x$ and allowing a bounded factor per remaining prime.

In particular the [fixed-set height bounds](FixedPlaces.md) extend to restricted Ore numbers. The extra term $S-(\lambda-2)\min(M,Z)$ counts at least the full contribution of every outside component of exponent at least two and base at most $H$, except possibly one, as well as a contribution from larger bases. For example if $\liminf (S-M)/H\ge 1/4$ then $\limsup W/H\le3/(4\lambda)$. Conversely, having the left side of (1) exceed $H$ by $\eta H$ forces $D\ge N^{\eta/2-o(1)}$. These are necessary conditions. Neither the restricted Ore conjecture nor the odd perfect number problem is settled.

## 1. Distributing the cost of small bases

For $s_x=1+x+\cdots+x^{a_x}$ put $U_x=\log[s_x]_F$. We claim
$$
       \sum_{x\mid N}\left(U_x-(\log(x/H))_+\right)_+=o_F(H),      \tag{2}
$$
where the sum is over primes. This claim allows arbitrary exponents and arbitrary odd integers.

For each $q\in F$ dividing $s_x$, let $\zeta_q$ be the $(q-1)$st root of unity in $\mathbb Q_q$ lifting $x\bmod q$. By lifting the exponent as in [FixedPlaces, Section 1](FixedPlaces.md),
$$
 U_x\le\log L_x+\log(a_x+1),\quad
 L_x=\prod_{\substack{q\in F\\q\mid s_x}}q^{v_q(x-\zeta_q)}.
$$
The length costs sum to $o(H)$. The same two-dimensional Subspace Theorem argument there gives $\log L_x\le(1+\epsilon)\log x+O_{F,\epsilon}(1)$. We use also $\omega(N)=O(H/\log H)$, since the product of $r$ distinct primes is at least $r!$.

Fix $A>1$ and $0<\delta<1$. For $x\le H^A$, the possible $L_x$ have log size $O_{F,A}(\log H)$ and there are only $O_{F,A}((1+\log H)^{|F|})$ choices. Each choice permits only boundedly many residue classes of $x\bmod L_x$ by the Chinese remainder theorem and the fixed list of roots. If
$$
                \log L_x>(\log(x/H))_++\delta\log H ,
$$
then $x<L_xH^{1-\delta}$. Each class has at most $1+H^{1-\delta}$ such positive integers. The total log cost of all exceptional bases in this range is $o(H)$. The rest contribute excess at most $\delta\omega(N)\log H=O(\delta H)$.

Above $H^A$ the total excess is at most
$$
      \epsilon H+O_{F,\epsilon}(\omega(N))
            +\frac H{A\log H}\log H.
$$
First take $H$ to infinity with parameters fixed. Then let $\epsilon,\delta$ tend to zero and $A$ to infinity. This proves (2). In particular for any selection of components counted in $S$,
$$
                    2\sum U_x\le\sum(h_x-B_x)+o(H).                \tag{3}
$$
The total output from the members of $F$ is $o(H)$ by (2). A second consequence, **with no restriction on the number of odd exponents**, is
$
   \log[N]_F-\log[D]_F
       \le \sum_{\substack{x\mid N\\x>H}}\log(x/H)+o_F(H).
$
Indeed the left side is the log of the $F$-part of $\gcd(N,\sigma(N))$ and hence is at most $\sum U_x$. This forces any positive limiting share held at fixed primes and actually supplied to be matched by prime bases above $\log N$, each counted only once and only for its log excess above that threshold.

## 2. Paying for a missing supplier

For each $q\in F$ retain exactly $\min(v_q(N),v_q(\sigma(N)))$ copies from the product of the $s_x$, in any allocation among sources. Write $V_x$ for the total log of the copies retained from $s_x$. Thus
$$
 0\le V_x\le U_x,\qquad
 \sum V_x=W-\delta,\qquad \delta=\log[D]_F.
$$
The identity uses $v_q(D)=(v_q(N)-v_q(\sigma(N)))_+$. No perfect-number equation is needed.

Put $\rho=3-\lambda$. Using (3) for all outside sources of exponent at least two gives
$$
           3W+S\le H+2\delta+2\min(W,Z)-Z+o(H).                    \tag{4}
$$
Indeed the possible exponent-one source accounts for at most $\min(W,\log(E+1))$ retained output and uses height $Z$. If it lies in $F$, its height is bounded and can be absorbed into the error. Since
$$
            2\min(W,Z)-Z-\rho W\le (1-\rho)Z,
$$
we already have
$$
              \lambda W+S\le H+2\delta+(\lambda-2)Z+o(H).            \tag{5}
$$

If $Z=o(H)$ this suffices. If $Z$ is comparable to $H$ and $E\nmid\sigma(N)$, then $E\mid D$ and $E\notin F$, so $Z\le\log(D/[D]_F)$. This proves both denominator estimates in this case. For all limiting statements we may pass to convergent subsequences of the normalized quantities.

## 3. Reusing the two-source estimates

In the remaining case $Z$ is comparable to $H$ and $E\mid\sigma(N)$. Choose **any** prime $p$ such that $E\mid s_p$. Then $p\ne E$, $b=a_p$ is even, and
$$
               G_{b+1}(p)=mE,\qquad T=E+1 .
$$
There may be several suppliers and several copies of $E$. The estimates of [FixedPlaces, Sections 4 and 5](FixedPlaces.md) through their local inequalities use just the displayed equation, the parity conditions, unbounded $E$, and fixed places. In particular the local bounds before comparison with $W$ apply here. We check the comparison separately, since the available copies may exceed the demand.

**Case $p\notin F$.** Set $C=U_p+U_E=\log[m]_F+\log[T]_F$ and $C'=V_p+V_E$. Applying (3) to the other outside sources yields
$$
         3W+S\le H+2\delta+B_p+2C'-h_p-Z+o(H).                       \tag{6}
$$
If $b=2$, then $B_p\le2\log H=o(H)$. Section 4 gives
$$
              2C-h_p-Z\le (4/33)C+o(H)\le\rho C+o(H).
$$
Subtract $2(C-C')$ to obtain $2C'-h_p-Z\le\rho C'+o(H)\le\rho W+o(H)$. This proves $\lambda W+S\le H+2\delta+o(H)$.

If $b\ge4$, that section gives $2C-h_p-Z\le o(H)$. Indeed a positive limiting excess would require $\log[m]_F$ comparable to $H$, so (1) of that note forces $b$ bounded and the fixed-degree exclusion applies. Since $C'\le C$, the last three explicit terms in (6) after $B_p$ have nonpositive sum up to $o(H)$. Take (6) with weight $1-\rho$ and (4) with weight $\rho$, using $2\min(W,Z)-Z\le W$. This gives
$$
             \lambda W+S\le H+2\delta+(\lambda-2)B_p+o(H).           \tag{7}
$$

**Case $p\in F$.** Let $U=\log[T]_{F\setminus\{p\}}$, and let $U'$ be the log of the retained output of $E$ into $F\setminus\{p\}$. Equations (7) and (8) of that note, before the comparison with $w$, give
$$
                2U_E-Z\le\rho(h_p+U)+o(H).
$$
For a singleton we have $U=0$. Since $U_E-V_E\ge U-U'$ and $h_p+U'\le W$, the same subtraction shows $2V_E-Z\le\rho W+o(H)$. Here all the components counted in $S$ are still available in (3). Consequently (7) holds with $B_p$ replaced by zero.

Thus in the supplied case we can use the least $B_p$ over eligible suppliers, using zero for a supplier inside $F$. In particular we can use $M$. Combining with (5) proves (1), including the stated refinement. $\square$

## 4. What remains possible

Even with $D=1$, large primes occurring to the second power can contribute only $2\log H$ each to $S$ while their own log heights are much larger. Also a single large supplier to the exceptional prime can receive the discount in (1). The theorem does not rule out these possibilities. It extends the fixed-place method beyond exact equality and charges the denominator only where an actual shortage occurs.

The [finite verifier](source/OreBudget-source/verify.py) checks the valuation identities, the lifting and root decomposition, and the inequalities used in retaining outputs. The asymptotic estimates are proved in the text.
