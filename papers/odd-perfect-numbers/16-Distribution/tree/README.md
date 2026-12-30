# An infinite prime tree with exact divisor-sum balance

Jacob Sussman · AI-assisted proof draft for independent review · 30 December 2026

## 1. The obstruction to a local contradiction

For an odd integer $N=\prod p^{a_p}$, perfection requires
$$
   \sum_p v_q(\sigma(p^{a_p}))=a_q\quad(q\text{ odd prime}),\qquad
   \sum_p v_2(\sigma(p^{a_p}))=1,\qquad
   \prod_p I(p^{a_p})=2,\quad I(n)=\sigma(n)/n.                    \tag{1}
$$
Set $a_q=0$ off the support. In a **finite** factorization the valuation equations already imply the product equation. We ask what happens when we retain these equations but allow infinitely many distinct prime bases. We only ever evaluate $\sigma$ on finite integers.

**Proposed theorem.** There is a countably infinite set of distinct odd primes with finite positive exponents satisfying all of (1). One prime has exponent one and is $1\bmod 4$. All others have even exponents. Join $p$ to $q$ by one directed edge of weight $v_q(\sigma(p^{a_p}))$ when this is positive and $q$ is odd. Ignoring orientation, the graph is a connected, locally finite tree. All sums at a single prime are finite. The log product converges absolutely.

We can start with $13^1$ and the edge $13\to7$. Alternatively the entire support can avoid **any prescribed finite initial interval**. More generally with this alternative start the real product can be prescribed to be any $C>1$, with the same valuation equations.

There is no odd perfect integer in this construction. Every finite truncation below is strictly deficient when $C=2$. The graph exhibits a specific failure of a proposed route to a contradiction. Arithmetic of actual divisor sums, exact balance at each prime and even the real product together do not force bounded rank or a finite support in this enlarged problem. A proof about integers can exploit properties that fail here, including the compulsory return of a path in a finite directed graph.

## 2. Supplying one copy at a time

Call an odd prime $v$ eligible if $v-1$ has an odd prime divisor. Write $G_d(t)=1+t+\cdots+t^{d-1}$. We use two elementary operations, one of which uses a quantitative theorem on primes in progressions.

**Incoming copy.** Fix an odd prime $d$ and a nonempty finite list of distinct targets $v$ with $v\equiv1\bmod d$. Given any finite set of already used primes, including the targets, we can introduce a new eligible prime $t$ with exponent $d-1$ so that

* each target occurs exactly once in $G_d(t)$,
* every other factor is a new prime $q\equiv1\bmod d$, with arbitrary multiplicity,
* the sum of $1/t$ and the reciprocals of the distinct new factors is as small as desired.

To prove this, for each target take a residue of exact order $d$ modulo $v$. It is a simple root of $G_d$ modulo $v$, since $v>d$ and the root is different from one. Exactly one lift modulo $v^2$ is a root. Choose any other lift. Take an auxiliary odd prime $b$ different from $d$ and all targets. Impose $t\equiv1\bmod b$, so $t$ will be eligible and $G_d(t)\equiv d\not\equiv0\bmod b$.

For large $M$ above all these fixed primes and all previously used primes, impose $t\equiv-1$ at every other prime up to $M$. Here $G_d(-1)=1$ since $d$ is odd. The Chinese remainder theorem gives a reduced progression with modulus
$$
                 m=\prod_{q\le M,\ q\ {\rm prime}}q
                        \prod_{\text{targets }v}v .
$$
Choose the least positive prime $t$ in it. Then $t>M$, since the modulus contains every prime up to $M$. By [Linnik's theorem](https://arxiv.org/abs/0906.2749) we have $t\ll m^{L}$ for an absolute $L$, hence $\log t=O(M)$ by Chebyshev's estimate. All factors except the targets exceed $M$, are different from $t$, and have order $d$ for $t$ modulo that factor. Indeed the only possible exception would be $d$, already excluded. Their reciprocal cost is bounded by
$$
        \frac{\log G_d(t)}{M\log M}\ll \frac{d}{\log M}.
$$
First fix the entire target list and $d$, then let $M$ grow. No uniform smallness in the size of that list is required.

**Outgoing sum.** Suppose an eligible prime $v$ has already received $k$ copies and its exponent has not yet been set. Choose a prime $\ell$ larger than every prime used so far and with $\ell-1>k$. Set $a_v=\ell-1$. Every factor $q$ of $G_\ell(v)$ has order $\ell$ for $v$ modulo $q$, since the exceptional factor $\ell$ would require $v\equiv1\bmod\ell$. Thus $q>\ell$ is new and eligible. The sum of reciprocals of the new primes is at most
$$
         \frac{\log G_\ell(v)}{\ell\log\ell}\le\frac{\log v}{\log\ell},
$$
again arbitrarily small. Each new prime records the actual multiplicity it received.

## 3. Maintaining the product

Work in logarithms. An assigned exponent contributes $\log I(p^a)$. An unset exponent is temporarily charged its upper bound $\log(p/(p-1))$. Call the sum of these charges $U$. Each charge is at most $3/(2p)$, and at least $\log(1+1/p)\ge1/(2p)$, so the preceding small-cost operations also work for charges. Fix a target $C>1$ and keep $U<\log C$ at every finite stage.

For $C=2$ start with $13^1$, recording $14=2\cdot7$. The prime 7 is unset with one copy already received. Both primes are eligible, and the starting upper product is $(14/13)(7/6)=49/39<2$. More generally this start works for any $C>49/39$. Section 5 supplies other starts.

Keep a first-in, first-out queue of unprocessed vertices, initially including the Euler prime and all its odd outputs. There are just two kinds.

* An unset target has received a positive finite number of copies. When processed, use the outgoing operation above. Choosing its actual exponent reduces its own charge. Make the additional charges fit strictly inside the available slack. Enqueue all new targets with their multiplicities.
* A vertex already assigned at birth is the Euler prime or a supplier from the incoming operation. Its outgoing factors have all been recorded and it has received no copies yet.

In either case the deficit in incoming copies is now a strictly positive finite integer. Pick an odd prime $d\mid v-1$ for the current vertex $v$. For each missing copy introduce a fresh supplier by the incoming operation. Until the last copy use only $v$ as target, choosing the charges strictly within the remaining slack. Enqueue the new supplier and every new output. The suppliers are assigned their exponents at birth. Their new targets are unset. Old vertices other than $v$ never receive another copy during this procedure.

**Tuning the last copy.** At the last copy in stage $j$, put $g=\log C-U>0$. In addition to $v$ choose a finite set of fresh primes $q\equiv1\bmod d$ with total unset charge strictly below $g$ and within $2^{-j}$ of it. This is possible since the reciprocals in the progression diverge by the prime number theorem for fixed progressions. Skip all used primes and all terms at least $2^{-j}$, and stop just before the next term would meet or exceed the gap. The list can be empty apart from $v$.

Apply the incoming operation to this entire list, choosing $M$ after the list is fixed. It puts one copy at each prescribed target and costs arbitrarily little more than the charge of the list. Enqueue all new vertices, including the prescribed new targets. The resulting upper sum $U_j$ satisfies
$$
                        0<\log C-U_j<2^{-j}.                     \tag{2}
$$
The current vertex is now exactly supplied and is never processed again. New vertices of both types can be processed by the same rules.

## 4. Passing to the infinite object

Every step is finite and introduces at least one new supplier. Each queued vertex has only finitely many predecessors in the queue, so it is processed after finitely many steps. Every output of an assigned power is recorded in full and later steps never send another copy to a completed vertex. Each incoming operation attaches a new star to exactly one old vertex. Each outgoing operation attaches new leaves at one old vertex. With edge multiplicities recorded as weights the graph stays a tree. Finite exponent and finite divisor sum imply finite degree at each vertex. There is only one factor of two, from the initial Euler prime.

For every finite stage, the sum of $1/p$ over all vertices born so far is at most $2\log C$ by the lower charge bound. Hence the full reciprocal sum converges. The difference between $U_j$ and the sum of the **eventual** log contributions on vertices born by stage $j$ tends to zero. Indeed these differences are dominated by the summable $3/(2p)$ and vanish eventually at each vertex. The unborn tail also tends to zero. Equation (2) proves that the infinite product is $C$.

In particular the valuation identities do not determine this real product in the infinite problem. Cancelling all terms in the difference of the two divergent log sums would be invalid. The finite total is that of their rowwise differences.

The ordinary valuation rows have infinite rational rank. Every stage introduces a supplier pointing to its processed vertex, and all its other targets are new. Select one such row at each stage and use the processed vertices, in order, as columns. A later row never meets an earlier processed vertex. The resulting triangular minors have diagonal one, so even their ranks modulo two grow without bound.

## 5. Starting beyond any bound

This section is optional for the $13\to7$ example. Choose $M$ above the desired lower cutoff and at least 7. Set $m=4\prod_{3\le q\le M}q$ over odd primes. Consider primes $E\in[x,2x]$ congruent to 1 modulo $m$, letting $x$ grow **after** fixing $M$. Then $E$ is eligible, $v_2(E+1)=1$, and all odd primes dividing $E+1$ exceed $M$.

For $M<q\le(\log x)^2$ prime, the fraction of these $E$ with $q\mid E+1$ is at most $2/(q-1)$ for large $x$, uniformly by the [Siegel–Walfisz theorem](https://mathworld.wolfram.com/Siegel-WalfiszTheorem.html) at moduli $m$ and $mq\le(\log x)^3$. Thus the mean sum of reciprocals of these factors is $O(1/M)$. Larger factors contribute only $O(1/\log x)$ for each $E$, by the trivial bound on their number.

We must exclude primes $q$ for which $q-1$ is a power of two. In the first range their total probability is $O(1/M)$ by summing $2/(q-1)$ over $q=1+2^i$. In the larger range up to $2x+1$, the count of offending integers is at most
$$
        \sum_{\substack{(\log x)^2<1+2^i\le2x+1}}
              \left(1+\frac{2x}{1+2^i}\right)
            =O(x/\log^2 x+\log x).
$$
For fixed $M$ this is negligible compared with the number of eligible progression primes, asymptotic to $x/(\varphi(m)\log x)$. By Markov's inequality we may choose $M$ sufficiently large and then $x$ sufficiently large so that some $E$ avoids all forbidden factors and has the sum of the reciprocals of its odd output primes as small as needed. Start with $E^1$ and the prime factors of $(E+1)/2$ unset with their exact received multiplicities. The upper log sum is below $\log C$. All subsequent operations can require every new vertex to exceed the initial cutoff.

## 6. Finite integers that pass every fixed local test eventually

Take $C=2$. At stage $j$ keep all assigned powers. For each unset vertex supply a temporary even exponent of the form $\ell-1$ for a prime $\ell$ larger than $j$, every current base and one plus the copies already received. Then every odd output of that temporary power is larger than every current vertex and larger than $j$. Call the resulting integer $N_j$. Temporary exponents do not set exponents in the queue. They can be chosen to increase when replaced, requiring any future final choice at that vertex to exceed the last temporary value. Thus $N_j\mid N_{j+1}$ can be imposed.

The following statements hold simultaneously.

1. $N_j$ is odd, with exactly one odd exponent, and $\sigma(N_j)/N_j<2$. This ratio tends to two by the same summable charge bound, or by monotonicity and exhaustion of all final powers.
2. At every prime **of** $N_j$ the incoming valuation is at most its exponent. Every processed prime has exact equality. Every assigned row has all its odd factors inside the current support. Temporary rows may send factors outside.
3. For every fixed prime $q$, eventually $v_q(\sigma(N_j))=v_q(2N_j)$. If $q$ never enters the infinite support, this holds because temporary outputs eventually exceed $q$ and assigned outputs are recorded. The prime 2 is exact from the start.
4. For every fixed radius, the undirected neighborhood of the Euler prime eventually agrees with the infinite weighted tree, with exact input and output at every vertex of the neighborhood. This follows by local finiteness and eventual processing. The triangular minors of Section 4 survive in these finite graphs.

Thus any fixed finite list of prime equations, any fixed neighborhood and any positive tolerance in the real product can be met together. The construction does **not** satisfy all equations on one finite support. A prime outside the current support receiving a factor violates its equation, even when it lies beyond every fixed inspection range.

## 7. The finite condition that fails

In an actual odd perfect integer every nonempty proper subset of its primes has an incoming and an outgoing edge. To see this let $D$ be the product of the corresponding exact prime powers. With no outgoing edge, the odd part of $\sigma(D)$ divides $D$. If $D$ omits the Euler prime this contradicts $\sigma(D)>D$. Otherwise $D$ is a proper deficient divisor, so $D/2<\sigma(D)/2<D$. No proper divisor of $D$ is that large. Applying the outgoing result to the complement gives the incoming result.

The resulting finite graph is strongly connected. In particular every edge lies on a directed cycle. In the tree there is no directed cycle. Every **finite** nonempty set nevertheless has both kinds of crossing edges. For outgoing edges use the same proper-divisor argument, since the finite subproduct is strictly below two. For incoming edges, if every demand in a finite set were met internally, following suppliers would produce a directed cycle. The failure becomes visible on an infinite cut, for example on the two sides of one edge. The companion [construction with directed returns](../Returns.md) imposes strong connectivity as well. It shows why this difference alone cannot finish the proof.

## 8. Finite check and scope

The [witness](witness.json) gives 87 prime powers from a small search using the same attachment rules with directly tested factors. Its root has $13^1$, with $13\to7$ and $29\to13$ because $1+29+29^2=13\cdot67$. The [checker](check.py) recomputes exact valuations at every internal prime, checks the tree, and verifies complete input and output at every vertex through radius two. The example demonstrates the local equations. It is deficient and does not demonstrate convergence. The proof of convergence uses the unbounded construction above.

The [optional generator](generate.py) uses SymPy 1.14 to look for small choices. The checker uses the Python standard library and has no dependence on the search. No claim of priority or formal verification is made.

