# Stationary concentration forces a barrier to the Euler prime

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. Two ways to measure concentration

Assume $N$ is odd perfect. Let $S$ be its prime divisors, $a_i=v_i(N)$, $E$ its unique prime of odd exponent and $s_i=\sigma(i^{a_i})$. Write
$$
 h_i=a_i\log i,\quad H=\log N,\quad \nu_i=h_i/H,\quad
 b_i=\log(s_i/i^{a_i}),\quad B=\log 2 .
$$
The **supplier walk** traces a uniformly chosen copy of $i$ back to the component $j^{a_j}$ whose divisor sum supplied it. Define
$$
 P_{ij}=v_i(s_j)/a_i,\qquad M_{ij}=h_i P_{ij},\qquad
 r_i=\pi_i/h_i ,
$$
where $\pi$ is stationary probability for $P$. The row and column sums of $M$ are $h_i$ and $h_i+\delta_i$, respectively, with $\delta_i=b_i-B{\bf1}_{i=E}$. This follows from $\sigma(N)=2N$, which also gives $\sum b_i=B$ and exactly one even divisor sum. The walk is irreducible since the product of any nonempty proper supplier-closed set of components would divide its own divisor sum despite having abundancy strictly between one and two. The stationarity equation $\sum_i M_{ij}r_i=h_jr_j$ forces $r_E=\min r$ since $\delta_j>0$ elsewhere. Hence $r_E\le 1/H$.

The two probability measures $\pi,\nu$ need not be identified. We prove conditions for a large discrepancy using escape probabilities and electrical resistance. We also give a limit theorem for reversing the walk. All three tests apply without restrictions on the primes or exponents. They do not by themselves exclude odd perfect numbers.

## 2. Escape costs exactly the excess weight

For a nonempty set $A$ avoiding $E$ let $\tau_A$ be the first visit to $A$ including time zero, and $\tau_A^+$ the first strictly positive visit. Put
$$
 q_j=\Pr_j(\tau_A<\tau_E),\qquad
 p_i=\Pr_i(\tau_E<\tau_A^+)\quad(i\in A),\qquad
 d_i=\pi_i-r_Eh_i\ge0.
$$
Then
$$
 \boxed{\displaystyle
 \sum_{i\in A}d_i p_i
    =r_E\sum_j b_j q_j
    \le B/H .}                                                     \tag{1}
$$
In fact $d(I-P)=r_E\delta$ in row-vector notation. The vector $(I-P)q$ vanishes off $A\cup\{E\}$ by conditioning on the first step, and equals $p_i$ on $A$. At $E$ the coefficient $d_E$ vanishes and $q_E=0$. Multiplication proves (1). Equivalently $d_i/r_E$ counts expected visits to $i$ before hitting $E$, summed over starting states $j$ with weights $b_j$. These expectations are finite by finite irreducibility and satisfy the same linear equations with value zero at $E$.

For $\pi(A)>\nu(A)$ there is some $i\in A$ with $p_i\le B/[H(\pi(A)-\nu(A))]$. More precisely, for any $t>0$,
$$
     \sum_{i\in A:\ p_i\ge t}(\pi_i-\nu_i)_+\le B/(tH).
$$
For a single prime with $\pi_i-\nu_i\ge\epsilon>0$, the number of visits to $i$ starting there before hitting $E$ is geometric with mean at least $\epsilon H/B$. Every simple walk path $i=i_0,\ldots,i_k=E$ then satisfies
$$
             \prod_{j<k}\frac{a_{i_j}}{v_{i_j}(s_{i_{j+1}})}
                         \ge \epsilon H/B ,
$$
since following that path is an escape event. This is a test on actual divisor-sum multiplicities.

## 3. A resistance test for any two groups

Use the undirected network on $S$ with conductance $M_{ij}+M_{ji}$ between distinct vertices $i,j$. For disjoint nonempty sets $A,C$ define the effective resistance $R(A,C)$ by
$$
 \frac1{R(A,C)}
   =\min_{x|_A=1,\ x|_C=0}\sum_{ij} M_{ij}(x_i-x_j)^2 .
$$
Each ordered entry of $M$ is included once. In particular the conductance across a cut $U$ excluding $E$ is
$$
 2\log\frac{D}{\gcd(D,\sigma(D))}+\sum_{i\in U}b_i,
 \qquad D=\prod_{i\in U}i^{a_i},
$$
since $M(U,U^c)$ is exactly the logarithm of the factors of $D$ still required from outside.

Write $\eta=B/\log 3$, $\ell=-\log(1-\eta)$ and $\kappa=(\ell-\eta)/\ell^2$. If $\min_A r>\max_C r$, then
$$
   \boxed{\displaystyle
   \log\frac{\min_A r}{\max_C r}\le \frac B\kappa R(A,C).}        \tag{2}
$$
In particular $B/\kappa<1.9$. The ordinary and stationary weights of any nonempty set $A$ satisfy
$$
   \frac{\pi(A)}{\nu(A)}
      \le\exp\left(\frac B\kappa\max_{i\in A}R(\{i\},\{E\})\right),   \tag{3}
$$
where coincident endpoints have resistance zero. If the resistance diameter tends to zero, the two initial distributions give uniformly comparable probabilities with ratio $1+o(1)$ on every event in the path space of the same walk, by conditioning on its initial state. Conversely, if $\pi(A)/\nu(A)=D>2$, the set $A'=\{i\in A:\pi_i/\nu_i\ge D/2\}$ carries at least $\pi(A)/2$ and $R(A',\{E\})\ge (\kappa/B)\log(D/2)$.

**Proof.** For $u\ge r_E$ put $U=\{i:r_i>u\}$. The [stationary cut identity](https://github.com/jacobalansussman/mathslop/blob/ff9b62c3248bd1705c783809dc21adbfce3a950d/papers/odd-perfect-numbers/17-Stationarity/Fermat.md) follows by equating the two stationary flows across $U$ and subtracting the flows with constant density $u$:
$$
 \sum_{i\in U,j\notin U} M_{ij}(r_i-u)
 +\sum_{i\notin U,j\in U} M_{ij}(u-r_i)
      =u\sum_{i\in U}b_i\le Bu.                                  \tag{4}
$$
For $M_{ij}>0$, set $u=r_j$ if $r_i>r_j$ or take $u\uparrow r_j$ otherwise. Then
$$
        |r_i/r_j-1|\le B/M_{ij},\qquad
        |\log(r_i/r_j)|\le -\log(1-B/M_{ij})\le\ell.              \tag{5}
$$
Here $M_{ij}\ge\log i\ge\log3$. Equal densities require no limiting argument.

Put $a=\max_C r$, $b=\min_A r$, $L=\log(b/a)>0$, and clip each $r_i$ to $v_i\in[a,b]$. Divide (4) by $u^2$ and integrate over that interval. Replacing $r_i$ in the summands by $v_i$ can only reduce them. Each resulting edge contributes exactly
$$
 M_{ij}\big(v_i/v_j-1-\log(v_i/v_j)\big)
 \ge\kappa M_{ij}(\log v_i-\log v_j)^2.
$$
Indeed $(e^t-1-t)/t^2=\int_0^1 (1-s)e^{st}\,ds$ is increasing, with its continuous value at zero. Its minimum on $[-\ell,\ell]$ occurs at $-\ell$. The integrated right side is at most $BL$. Testing the resistance with $x_i=\log(v_i/a)/L$ proves (2). Equation (3) follows using $Hr_E\le1$.

For an arithmetic application, if there are edge-disjoint paths between $A,C$, give each path length equal to the sum of reciprocal conductances on its edges. The sum of the reciprocals of those lengths is at most $1/R(A,C)$ by Cauchy–Schwarz along each path. Thus many short independent routes preclude a high stationary density contrast.

## 4. Arithmetic growth around a stationary atom

Let $V_k(i)$ be the undirected ball of radius $k$ in number of edges. Define
$$
  F_k=\sum_{t=1}^k -\log\left(1-\frac B{\log(2\lceil t/2\rceil+1)}\right)
          =(B+o(1))\frac{k}{\log k}.
$$
Then
$$
 \sum_{j\in V_k(i)} h_j\le\frac{h_i}{\pi_i}e^{F_k},
 \qquad E\in V_k(i)\ \Longrightarrow\ \frac{\pi_i}{\nu_i}\le e^{F_k}. \tag{6}
$$
Indeed take a simple path and label each edge with the demanded prime of one of its positive directed entries. Any prime appears at most twice, so the $t$th smallest label is at least $2\lceil t/2\rceil+1$. Sum (5) along the path. Every vertex in the ball has density at least $r_i e^{-F_k}$. Summing proves the first estimate and using $r_E\le1/H$ proves the second. The asymptotic follows by comparing the summands to $B/\log t$ and summing, for example by differences of $t/\log t$.

Thus if $D=\pi_i/\nu_i\to\infty$, even allowing paths that run against the walk direction, the distance to $E$ is at least $(1/B-o(1))\log D\log\log D$. This follows by inserting $(1/B-\epsilon)\log D\log\log D$ in (6) for any fixed small $\epsilon>0$.

## 5. Either the reversed walk simplifies or a different infinite system is needed

The time reversal of a stationary supplier walk and the walk choosing each odd output in proportion to its log size have respective kernels
$$
       P^*_{ji}=M_{ij}r_i/(h_jr_j),\qquad
       Q_{ji}=M_{ij}/(h_j+\delta_j).
$$
For every vertex $j$,
$$
             \|P^*_{j\cdot}-Q_{j\cdot}\|_{\rm TV}\le B/h_j.       \tag{7}
$$
To see this, the sum of the positive entries of $M_{ij}(r_i-r_j)$ over $i$ is at most $Br_j$ by (4) at $u=r_j$. The absolute sum of the negative entries is at most $Br_j$ by the left limit, or zero at $E$. Normalizing $M_{ij}r_j$ to match the sum of $M_{ij}r_i$ adjusts entries in a common direction, so one of the two bounds still applies. Now the positive and negative totals agree. Division by $h_jr_j$ proves (7), with total variation defined as half the absolute sum of probability differences.

For $m$ steps started from $\pi$ in both chains, the total variation of their path laws is at most $mB\sum_j\pi_j/h_j$. Indeed telescope one kernel at a time with the stationary kernel $P^*$ before the replacement, and sum the one-step errors. Thus the comparison is asymptotically exact for each fixed horizon if stationary mass leaves every bounded-height region.

**What if it fails to leave?** Along any sequence of hypothetical candidates with $H\to\infty$, if for a fixed $T$ the stationary mass on $h_i\le T$ does not tend to zero, then there must exist an infinite strongly connected system of actual odd prime powers with **all** of the following properties.

1. Every exponent is positive, finite and even. Every prime receives exactly its exponent in copies, and no outside prime is produced.
2. The product of the abundancies converges to a number in $(1,2]$. There is no Euler prime.
3. The supplier walk has a stationary probability. The ball bound in (6) holds, and the effective resistance from a fixed vertex to the outside of increasing finite sets tends to infinity.

**Proof.** Use zero exponents and densities for absent primes. By diagonal extraction make each exponent stabilize or tend to infinity, and every $r_i$ converge. Retain the primes with positive limiting $r_i$. There is at least one, since bounded height leaves only finitely many possibilities and the indicated stationary mass stays positive on a subsequence. Every retained exponent stabilizes since $h_i r_i\le1$. The Euler vertex cannot be retained whenever it occurs infinitely often, since $r_E\le1/H$.

For any retained vertex all its neighbors have density bounded below uniformly by (5). Hence their heights are bounded and they belong to a fixed finite list. Once exponents in this list stabilize or exceed that bound, the incident edges stabilize, and all neighbors are retained. This gives both the exact valuation equations and the stationary equations on the retained graph by passage through finite sums. The limiting weights $h_i r_i$ sum to at most one, as seen on every finite subset. Likewise $\sum b_i\le B$.

In this positive finite invariant measure each weakly connected component is strongly connected. The set reachable from a vertex has no outgoing flow, so it has no incoming flow either by stationarity. Take one component and normalize its invariant measure. This component cannot be finite, because its product of prime powers would equal its divisor sum while each individual abundancy is larger than one.

For the last claim, write $r$ for the normalized density. Each positive upper level set is finite since $h_i\ge\log3$. Thus (4) applies on this graph at every $u>0$, since the imbalance of each column is now $b_i$. The proof of (6) still holds. For fixed $i$ take $U_L=\{j:r_j>r_i e^{-L}\}$. The clipped test used in (2) is supported on this finite set and equals one at $i$. It gives resistance at least $\kappa L/B$ to its complement. Resistance to the outside of larger finite sets only increases, since a potential extended by zero is still admissible. This proves the claim.

The previously constructed [infinite directed system](https://github.com/jacobalansussman/mathslop/blob/cfe5b5e86200ba51ec1d41895a6f2c9e7360adc8/papers/odd-perfect-numbers/16-Distribution/Returns.md) has an Euler prime and lacks a stationary probability. It cannot supply this obstruction. Excluding the new all-even system is an open step here.

## 6. A limitation even with small-set escape

Even if (7) tends uniformly to zero and every ordinary weight $h_i/H$ vanishes, a stationary atom can persist in a network satisfying strong escape bounds on every fixed number of vertices.

For $n\ge2$, put $k=n^3$, take vertices $0,\ldots,k$ with $E=0$ and only consecutive links. For $0\le i<k$ set
$$
  M_{i,i+1}=s_i+u_i,\quad M_{i+1,i}=s_i,\quad
  u_i=1-i/(2k),\quad s_i=n+\frac{k}{(k-i)(k-i+1)}.
$$
Here $s_i$ are just edge parameters. Take $h_i$ as row sums. Column excesses are $-1$ at zero, $1/(2k)$ at internal vertices and $u_{k-1}$ at the last vertex. Scaling the whole matrix by a positive constant preserves both probability measures. Thus the drift can be scaled to match $B-b_E$ for any $0<b_E<B$.

For every proper nonempty $m$-set $V$ put $J=M(V,V^c)$ in the unscaled matrix. Then
$$
                   \sum_{i\in V} h_i\le (2m^2-1)J+m-1 .             \tag{8}
$$
Indeed the mass is $J$ plus the two directions on every internal link. On an interval of $a$ vertices starting at $i>0$, use the left outgoing link of weight $s_{i-1}$ and put $t=k-i+1\ge a$. The sum of the $a-1$ internal $s$ values divided by $s_{i-1}$ is at most
$$
  \sum_{j=1}^{a-1}\frac{t(t+1)}{(t-j)(t-j+1)}
       =\frac{(t+1)(a-1)}{t-a+1}\le a^2-1.
$$
An interval starting at zero has a right outgoing link dominating each internal $s$ value. Add the bounds over the interval components and use $u_i\le 1$. This proves (8). In particular, for $m$ fixed, a positive fraction of the group's weight must cross its boundary uniformly in $n$.

Detailed balance gives $r_{i+1}/r_i=1+u_i/s_i$. Set $r_k=1$ before normalizing. On links with $k-i\ge n$, $s_i\le2n$ so the ratio is at least $1+1/(4n)$. Hence $\sum_i r_i=O(n)$ by a geometric series. For each fixed $t\ge0$ we have $r_{k-t}\to1$. The constant part $n$ and drift in all links contribute only $O(n^2)$ to $\sum h_i r_i$. The remaining contribution, divided by $k$, tends to
$$
            2\sum_{t\ge1}\frac1{t(t+1)}=2
$$
by summable domination. Consequently $\pi_k\to1/4$ and $\pi_{k-1}\to1/3$, whereas $\max_i h_i/H=O(1/n)$. More generally, replacing the denominator $t(t+1)$ by $[t(t+1)]^\beta$ for fixed $1/2<\beta<1$ gives a positive limiting endpoint mass and a bound $O_\beta(m^{2\beta})J$ in (8). Indeed the sum of link ratios is bounded by $[a(a+1)]^\beta\sum_{t\ge1}[t(t+1)]^{-\beta}$, and the geometric-series argument starts at $k-i\ge n^{1/\beta}$, so the constant part contributes $O(n^{1+1/\beta})=o(k)$.

This abstract example lacks the prime-power equations. It shows why accurate local reversal and even nearly linear bounds in group cardinality for the ratio of mass to outgoing flow do not suffice to transfer dispersion from $\nu$ to $\pi$.

The [checks](check.py) use exact rational arithmetic on finite controls. They do not verify the existence of a perfect number, the existence of a trapped all-even system, or any of the infinite-limit assertions.
