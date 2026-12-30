# Exact prime balance with directed returns

Jacob Sussman · AI-assisted proof draft for independent review · 30 December 2026

## 1. What if every edge has to come back?

In an odd perfect number, drawing arrows from each prime power to the primes in its divisor sum makes every prime reachable from every other prime. The cut proof is in [the tree construction, Section 7](tree/README.md). That construction lacks this property. Here we impose it as well.

Use distinct odd primes $p$ in a finite or countable support $\mathcal S$, with positive finite exponents $a_p$. Set $s_p=\sigma(p^{a_p})$ and $I(p^{a_p})=s_p/p^{a_p}$. Put $a_q=0$ outside the support. Require

$$
 \sum_{p\in\mathcal S}v_q(s_p)=a_q\quad(q\text{ odd prime}),\qquad
 \sum_{p\in\mathcal S}v_2(s_p)=1,\qquad
 \prod_{p\in\mathcal S} I(p^{a_p})=2.                             \tag{1}
$$

Draw $p\to q$ when $q$ is odd and $v_q(s_p)>0$. The graph is strongly connected if every ordered pair is linked by a finite directed path. The factors $s_p$ are always ordinary finite geometric sums. No divisor sum is taken of an infinite integer.

**Theorem 1 (proposed).** There is an infinite support satisfying (1) with a **strongly connected** graph. The Euler prime is $13$ with exponent one and every other exponent is even. Alternatively every prime can exceed an arbitrary prescribed bound, with the Euler prime allowed to vary. In that version the product can be prescribed to equal any $C>1$ while keeping both valuation equations.

**Theorem 2 (proposed).** For strongly connected systems satisfying (1), finiteness of the support is equivalent to existence of a stationary probability for the walk
$$
                   P_{ij}=v_i(s_j)/a_i.                            \tag{2}
$$
This walk goes from a demanded copy to its supplier, reversing the arrows above. Consequently even the strong connectivity in Theorem 1 leaves a distinction between local conservation and a finite perfect number.

In the construction there are nested finite **deficient** integers whose graphs on their own primes are strongly connected. Their abundancies tend to two. Every fixed prime equation becomes exact and stays exact. Their ranks tend to infinity, even modulo two. None has all the required prime equations at once.

## 2. The step that closes a cycle

Call a prime eligible if its predecessor has an odd prime divisor. Suppose $v$ is an eligible prime waiting for its exponent, and $S$ is a different eligible prime needing a copy. Fix an odd prime $d\mid S-1$. Take any finite list $\mathcal T$ consisting of $S$ and possibly some fresh primes $q\equiv1\bmod d$ different from $v$. Write $G_n(x)=(x^n-1)/(x-1)$.

We will introduce a fresh prime $t$ and make
$$
                 v\ \longrightarrow\ t\ \longrightarrow\ S .
$$
The first sum is $G_n(v)$ with $n=(t-1)/2$. The second will include $G_d(t)$, with exactly one copy of each prime in $\mathcal T$. Apart from those prescribed copies, the two sums avoid any fixed finite list of old primes, and the sum of reciprocals of **all distinct new factors** apart from the prescribed list can be made arbitrarily small. We include $t$ in this small cost. The length $n$ can be arbitrarily large.

Choose $M$ larger than all fixed data and impose the following reduced residue class modulo $m$.

* Require $t\equiv3\bmod4$.
* For each $q\in\mathcal T$ choose a residue of order $d$ modulo $q$. This is a simple root of $G_d$ since $q>d$. Of its $q$ lifts modulo $q^2$, choose one of the $q-1$ for which $q^2\nmid G_d(t)$.
* Require $t\equiv-1\bmod q$ at every other odd prime $q\le M$, including $v$.

Here $m$ is the product of 4 and the indicated odd prime powers. The Chinese remainder theorem applies. For a prime $t$ in this progression above $M$, $n$ is odd, has no prime factor at most $M$, and $t$ itself is eligible. At a prescribed prime the chosen residue is different from one. At the others $G_d(-1)=1$. Quadratic reciprocity gives
$$
 \left(\frac vt\right)=(-1)^{(v-1)/2}\left(\frac tv\right)
       =(-1)^{(v-1)/2}\left(\frac{-1}v\right)=1,
$$
so $v^n\equiv1\bmod t$ and $t\mid G_n(v)$.

Each prime $q\mid G_n(v)$ has order $j>1$ for $v$ modulo $q$, with $j\mid n$. Order one would imply $q\mid v-1$ and $q\mid n$, impossible. Thus $q\equiv1\bmod j$ with $j>M$, so $q$ is fresh and eligible. The nonprescribed primes of $G_d(t)$ are also above $M$ and eligible by their order $d$. This proves all the required divisibilities. We still need to control how much the extra primes increase the real product.

## 3. An averaging argument for the cost

Keep $M$ and $m$ fixed. Average over primes $t$ in the chosen progression in $(x,2x]$, with $x$ arbitrarily large. For $1<j\le(\log x)^3$ coprime to $m$, the probability of any specified reduced class modulo $j$ is at most $2/\varphi(j)$ for sufficiently large $x$. This follows from the [Siegel–Walfisz theorem](https://mathworld.wolfram.com/Siegel-WalfiszTheorem.html) at moduli $m$ and $mj\le(\log x)^4$. The threshold for $x$ may depend on $m$.

For $q>M$ prime with $q\le(\log x)^3$ there are at most $d$ possible classes for $q\mid G_d(t)$. Hence the expected reciprocal cost of these primes is at most $2d\sum_{q>M}1/(q(q-1))$. Larger factors contribute $O_d(1/\log^2 x)$ deterministically by the size of $G_d(t)$.

The other output has a length that grows with $t$. For each possible order $j>1$, the corresponding primes divide $v^j-1$, so number at most $j\log v/\log 2$. They are distinct integers $1\bmod j$. Summing reciprocals of the smallest possible such integers bounds their total by $O_v(\log(2j)/j)$. In order to occur we must have $j\mid n$, hence $j>M$ and $\gcd(j,m)=1$. For $j\le(\log x)^3$ the event requires $t\equiv1\bmod j$. Thus this part of the expected cost is bounded by

$$
          O_v\left(\sum_{j>M}\frac{\log(2j)}{j\varphi(j)}\right)=o_{M\to\infty}(1).
$$

For convergence one may use $\varphi(j)\ge\sqrt{j/2}$, immediate on prime powers and then by multiplication. For $(\log x)^3<j\le x$ the trivial count $1+x/j$ over integers gives probability $O_m(\log x/j)$ since there are $\asymp_m x/\log x$ primes in the averaging set. The remaining expectation is at most

$$
         O_{m,v}\left(\log x\sum_{j>(\log x)^3}\frac{\log(2j)}{j^2}\right)
              =o_{x\to\infty}(1).
$$

Choose $M$ first so the convergent tails are small, then $x$ sufficiently large for that fixed modulus. Some $t$ has small **combined** cost. This use of two limits requires no uniform theorem at exponentially large moduli relative to $x$.

Finally we need $t$ itself to have some incoming demand left after receiving $v_t(G_n(v))$ copies. Set $a_t=de-1$ for an arbitrarily large prime $e$, so
$$
                G_{de}(t)=G_d(t)\,G_e(t^d).
$$
Take $e>t^d$ and larger than all primes so far including both output lists, and take $de-1>v_t(G_n(v))$. All factors of $G_e(t^d)$ exceed $e$ by their order $e$ for $t^d$. Their reciprocal sum is at most $d\log t/\log e$, arbitrarily small. In particular there is at least one fresh target. Extra factors shared by $G_n(v)$ and $G_d(t)$ cause no problem. We record their **total** multiplicities as soon as the step is complete.

## 4. Two queues and a convergent product

At the end of a stage the vertices with assigned exponents form a finite strongly connected graph. Every output of an assigned vertex has been recorded, including possible edges to unset targets. Keep two queues, each served in order of arrival.

* The first queue consists of unset targets. Each has already received a positive number of copies from assigned vertices. No existing target receives further copies while unset.
* The second consists of assigned vertices with a strictly positive deficit in incoming copies. A vertex remains at the front until all its missing copies have been supplied.

Initially assign $13^1$ and record $14=2\cdot7$. The queues are $[7]$ and $[13]$. The graph on the single assigned vertex is strongly connected. Set the target $C=2$. In the alternative version use the start in [the tree paper, Section 5](tree/README.md), placing every odd output of the initial Euler prime in the first queue and the Euler prime in the second. In both cases all vertices are eligible.

Let $U$ be the sum of $\log I(p^{a_p})$ for assigned vertices and the upper charges $\log(p/(p-1))$ for unset vertices. Initially $U<\log C$, since the first example has upper product $49/39$. At stage $i$ take the fronts $v,S$ and pick $d\mid S-1$ as above. Choose the additional new prescribed primes $q\equiv1\bmod d$ so their upper charges use strictly less than the gap $\log C-U$, leaving less than $2^{-i-1}$. This is possible since the charges tend to zero and their sum over the progression diverges by the fixed-modulus prime number theorem. Skip all used primes and all terms at least $2^{-i-1}$, and stop before meeting or exceeding the gap.

Use Sections 2–3 with this list. Choose $t$ large enough that $a_v=n-1$ exceeds the number of copies already received at $v$ and the reduction in its upper charge, $-\log(1-v^{-n})$, is less than $2^{-i-1}$. Make the extra charges strictly smaller than the positive leftover gap before that reduction, using $\log(p/(p-1))\le3/(2p)$. After assigning both $v$ and $t$ the new upper sum satisfies

$$
                         0<\log C-U_i<2^{-i}.
$$

The old assigned graph reaches $v$ via its recorded input. The path $v\to t\to S$ goes back into that graph. Thus adjoining both vertices preserves strong connectivity. The only old vertex gaining an input is $S$, which gains exactly one. Remove $v$ from the first queue and append every fresh target except $t$, including the new prescribed targets. Append $v,t$ with their positive deficits to the second queue and remove $S$ if filled. Neither queue runs out. Each vertex has finitely many predecessors, each with finite work, so every vertex is eventually assigned and then filled. Filled vertices stay filled.

The full support is infinite and strongly connected, being an increasing union of the assigned graphs. All assigned outputs were recorded in full, so no odd prime off the support ever receives a copy. The product converges to $C$ since the charges lie between $1/(2p)$ and $3/(2p)$, bounding the total sum of reciprocals by $2\log C$. At each vertex the provisional charge is eventually the exact log contribution. Summability allows passage to the limit. This proves Theorem 1.

## 5. Nested finite examples and unbounded rank

For $C=2$ take $N_i$ to be just the product of the assigned prime powers after stage $i$. These satisfy $N_i\mid N_{i+1}$, $\sigma(N_i)/N_i<2$, and $\sigma(N_i)/N_i\to2$. The graph restricted to the primes of $N_i$ is strongly connected. At every prime dividing $N_i$ incoming copies never exceed demand. For each fixed prime $q$, even off the support, eventually

$$
                       v_q(\sigma(N_i))=v_q(2N_i).
$$

The assertion for a fixed prime follows from eventual filling or permanent absence. It fails simultaneously at the moving boundary. Newly assigned vertices have deficits, and factors sent to unset targets are outside $N_i$. Every fixed finite-radius neighborhood of the Euler prime eventually stabilizes with full incoming and outgoing equations, by finite degree and eventual filling and assignment.

Take the first copy supplied to each successive distinct front $S$ of the second queue. The corresponding $t$ rows have one at that column and zero at all earlier such columns, since the earlier fronts have been filled. Arbitrarily large triangular minors with determinant one occur, including in the finite restrictions once those steps are complete. This proves unbounded rank over the rationals and over every prime field. It is a statement about these deficient examples.

An explicit small [cycle check](cycles.py) uses assigned powers $13^1,7^6,29^2,67^{16},443^2,4733^6$. For example
$$
 \sigma(13)=2\cdot7,\qquad
 \sigma(7^6)=29\cdot4733,\qquad
 \sigma(29^2)=13\cdot67 .
$$
The first three powers close a directed cycle. Two additional returns run through $67,443$ and through $4733$. Several demands are still short. This is a directly checked finite illustration, separate from the prime existence argument.

## 6. A finite condition that survives the comparison

We prove Theorem 2 by a cut argument related to the [stationary density calculation](https://github.com/jacobalansussman/mathslop/blob/264697ae33aada51457ccb469e826350d81f2971/papers/odd-perfect-numbers/15-Circulation/arithmetic/README.md). The Euler prime $E$ is the only one with even divisor sum. Put

$$
 h_i=a_i\log i,\quad b_i=\log I(i^{a_i}),\quad
 M_{ij}=h_iP_{ij},\quad
 \delta_i=b_i-\mathbf1_{i=E}\log2 .
$$

The row sums of $M$ are $h_i$ by the valuation equations. Its column sums are $h_j+\delta_j$ by factorization. Suppose there is a stationary probability $\pi$. By irreducibility it is strictly positive. Put $r_i=\pi_i/h_i$. For $0<u<r_E$, the set $A=\{i:r_i>u\}$ is finite since $h_i\ge\log3$ and $\sum_i\pi_i=1$. It contains $E$. If $A$ is proper, both cut flows are positive. Stationarity and the strict inequality inside $A$ imply

$$
 u M(A,A^c)
 < \sum_{i\in A,j\notin A} r_i M_{ij}
 = \sum_{i\notin A,j\in A} r_i M_{ij}
 \le u M(A^c,A).
$$

But the difference $M(A^c,A)-M(A,A^c)$ equals $\sum_{i\in A}\delta_i<0$, since the full log product is $\log2$ and every omitted $b_i$ is positive. All sums across the finite set are finite. This contradiction forces $A$ to be the whole support, proving finiteness. Conversely every finite stochastic matrix has a stationary probability, for instance by taking a subsequential limit of Cesàro averages of its iterates on any initial distribution.

For a finite perfect candidate the same argument gives $r_i\ge r_E$ at every vertex, hence $\pi_E\le a_E\log E/\log N$. For the infinite example there is no stationary probability. More concretely, on the increasing finite assigned graphs take the walk (2) with the missing probabilities kept as self-loops. **Every fixed vertex loses all stationary mass in the limit.** Otherwise a diagonal subsequence would give a nonzero pointwise limit of total mass at most one. Each fixed column has only finitely many possible inputs, the recorded factors of that vertex's fixed divisor sum and possibly itself. Its stationarity equation therefore passes to the limit. Normalizing gives the impossible stationary probability.

## 7. What remains open

A proof forbidding the finite case must use a property beyond the three equations and strong connectivity taken in isolation on a countable support. Theorem 2 identifies one exact difference, but stationarity itself is automatic for a finite candidate. The missing argument would have to make stationarity incompatible with the arithmetic, or impose another genuinely finite constraint. Neither theorem gives finiteness of odd perfect numbers or excludes an individual example. These are proof drafts, without a priority claim or formal verification.

