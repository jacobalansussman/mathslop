# Bounding the time spent inside any proper group

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

Here the arrow follows the **walk**, from a demanded prime to its supplier. When discussing delivery of a factor we explicitly use the other direction. Put $K=\omega(N)$, $H=\log N$, $B=\log2$ and use the prime weights, kernel and stationary density of [the density note](arithmetic/README.md),
$$
 h_i=a_i\log i,\quad P_{ij}=v_i(\sigma(j^{a_j}))/a_i,\quad
 M_{ij}=h_iP_{ij},\quad r_i=\pi_i/h_i .
$$

**Proposed bound.** Along any unbounded family of odd perfect numbers,
$$
 \max\left\{\frac{\max r}{\min r},\quad
 1+\frac B H\max_{i,j}\mathbb E_i\tau_j\right\}
 \le \exp\left[\left(\frac{11}{15}\log2+o(1)\right)
                         \frac{K}{\log K}\right].                \tag{1}
$$
Here $\tau_j$ counts the time to hit $j$ including time zero. The same time bound holds for first exit from any proper set, by choosing one outside target. The time estimate retains the factor $H$. This is a subexponential bound in $K$ on the **normalized** time. It gives no absolute bound on time independent of $N$. [The earlier report, Module 153](https://github.com/jacobalansussman/mathslop/blob/8e5db00e53df101d8b14025a35bc8cea644c421a/papers/odd-perfect-numbers/11-Results/2036.md) gives a different estimate using a product of exponents.

## 1. One inequality for both quantities

For any ordering of the vertices let $T_i$ consist of the first $i$, and put $C_i=M(T_i,T_i^c)$, the log of their missing prime copies. Every nontrivial cut has $C_i\ge\log3$ by irreducibility. The other direction has mass $C_i+\delta(T_i)$ where $\delta_j=\log I(j^{a_j})-B{\bf1}_{j=E}$. Thus $|\delta(T_i)|\le B$.

Order by decreasing $r$. Stationary flow across the cut gives $r_i C_i\le r_{i+1}(C_i+B)$, indexing by position. Now fix a target, and instead sort by decreasing hitting times $t_i$, with $t_K=0$. Summing $h_u(t_u-(Pt)_u)=h_u$ over $u\in T_i$ gives
$$
 H(T_i)=-\sum_{v\in T_i}\delta_v t_v+
 \sum_{u\notin T_i,v\in T_i}M_{uv}t_v-
 \sum_{u\in T_i,v\notin T_i}M_{uv}t_v.
$$
Consequently $C_i(t_i-t_{i+1})\le H+B(t_1-t_i)$, since the positive drift totals at most $B$. Adding the next time difference shows that $H+B(t_1-t_i)$ grows by a factor at most $1+B/C_i$. For either ordering the left side of (1) for that ordering is bounded by
$$
                   \prod_{i=1}^{K-1}(1+B/C_i).                 \tag{2}
$$
Ties can be resolved arbitrarily. In particular the two orderings need not agree.

## 2. Keeping track of copies

Let $x=K/(\log K)^5$ and take $K$ sufficiently large. By [the deletion theorem](WIDTH.md) we have $K\to\infty$. Call primes above $x$ large. For each cut count the number of **copies of large demanded primes** crossing in each direction, regardless of the supplying prime. Set $w_i$ equal to the larger count capped at four. Set it to four also whenever $C_i\ge4\log x$. Thus $C_i\ge w_i\log x-B$. A symbol below four bounds each of the two counts from above.

We can discard $o(K/\log K)$ positions and split the word into contiguous runs with the following properties.

* Every symbol in a run is in $\{1,2,3,4\}$. Indeed between any two zero cuts there must be a small vertex. Otherwise the nonempty intermediate set of large primes would receive every factor of its demand internally, contradicting irreducibility. Thus there are at most $1+x$ zero cuts.
* Every vertex between consecutive cuts of the run is ordinary and large. Delete the two adjacent cuts at each small vertex and at $E$.
* We may also discard cuts adjacent to every large vertex joined to a small one by an edge that crosses **some** cut of mass $C_i<4\log x$. For each small vertex, all such links on its left cross the closest such cut to its left. The same holds on its right. Both directions together at either cut have mass at most $8\log x+B$, and each link has mass at least $\log3$. Thus these deletions cost $O(x\log x)$ positions.

This last rule is about the endpoints of edges. A single edge can cross many cuts. We never charge it once per cut. In the windows below, every edge from an interior vertex to a small vertex crosses a cut of symbol below four separating the two. In particular each interior vertex of exponent two cannot supply 3. It is therefore $2\bmod3$ since $x>3$. Two such primes cannot supply one another, as every prime divisor other than 3 of $p^2+p+1$ is $1\bmod3$.

## 3. Forbidden words

In any three consecutive symbols $a,b,c$ below four, the two intermediate vertices receive at most $a+b$ and $b+c$ copies respectively. If both sums are below four, both exponents must be two. Neither supplies the other, so together they require $a+c\ge4$. This excludes
$$
                  111,\quad112,\quad121,\quad211 .
$$

We also exclude $11z11$ for $z=3$ or $4$, even when the central cut is arbitrarily wide. Call the four intermediate vertices $r,u,v,s$ in order. Every small vertex is outside this four-vertex window, across one of the outer unit cuts. The endpoints $r,s$ must each be ordinary squares receiving one copy on either side. They cannot supply each other. The single copy of $r$ supplied on the right must come from $u$ or $v$. A supplier beyond $s$ would use the slot already occupied by the copy of $s$ supplied from its right. Similarly $s$ gets a copy from the middle. These consume both outgoing delivery slots of the middle pair, one through each flanking unit cut. All odd outputs from the pair go to the pair itself or to $r,s$. The pair in turn receives at most two external copies.

If both middle vertices are squares, four external copies are necessary. If just one is a square, it cannot supply either endpoint, so its sum must be a power of the other middle prime. The exponent of this power is at least two since that prime needs at least four copies. This is impossible by the length-three case of [Bugeaud and Mihăilescu, Theorem NL](https://journals.msp.org/mscand/article/download/659/658), whose sole length-three example has base 18.

It remains to check two exponents at least four. Two odd prime powers cannot each supply a strict majority of the other's exponent. Indeed with bases $p,q$ and even exponents $a,b$, the numbers $U=p^{a+1},V=q^{b+1}$ would satisfy $U\mid(V-1)^2$ and $V\mid(U-1)^2$. Replace the larger, say $V$, by $(U-1)^2/V<U$. The divisibilities persist since the replacement is inverse to $V$ modulo $U$. The changed integer has the same square class as before. Descent ends at one, forcing an initial square, impossible. This is the [reflection argument](https://github.com/jacobalansussman/mathslop/blob/8e5db00e53df101d8b14025a35bc8cea644c421a/papers/odd-perfect-numbers/10-Cycles/Reciprocal-reflections-2026-12-21.md).

Thus one exponent must be four with two missing copies, and the other is fully supplied. Write the components as $p^4,q^b$ respectively. Then $p^2\mid G_{b+1}(q)$ and $q^b\mid G_5(p)$. In particular $q<p$, since $G_5(p)<(p+1)^4$. The odd integer $m=G_5(p)/q^b$ satisfies
$$
        m\equiv q(p+1)\pmod{p^2}
$$
because $q^{b+1}\equiv1\bmod p^2$. The residue displayed is positive, even and below $p^2$. Thus $m\ge p^2+q(p+1)>G_5(p)/p^2$. It follows that $q^b<p^2$ and $G_{b+1}(q)<2p^2$. This forces $G_{b+1}(q)=p^2$, excluded by the square case of the same classical theorem since $q>3$. This proves both exclusions.

## 4. From arithmetic rules to a bound for unlimited length

The program [learn.py](learn.py) generates the forbidden windows from these local constraints and infers how much recent history to retain. It uses one state per proper prefix of a forbidden word, including the empty prefix. When appending a symbol, reject a completed forbidden word. Otherwise retain the longest suffix which is a state. This suffices because any future completion spanning the present boundary must begin with such a suffix.

For each rule set the program tries periodic words of lengths up to seven, with reward $1/w$ per letter. This only gives a lower bound on the largest possible average. To prove the matching upper bound it searches for nonnegative rational values $F(s)$ satisfying on **every** allowed transition
$$
              1/w + F(s')\le 11/15+F(s).
$$
The [certificate](data/learning.json) has initial credit $8/15$. Summing along a run gives a total reward at most $11/15$ times its length plus $8/15$. The repeating word $11313$ attains the rate in this abstract language. This does not claim an arithmetic realization. The code checks every transition, and a separate replay checks the certificate without using the optimization routine.

At most one additional run starts per discarded symbol. Those symbols cost at most $\log(1+B/\log3)$ each in the log of (2). The other terms cost at most $B/[w_i(\log x-B)]$ each. Since $\log x\sim\log K$, equation (1) follows. If the local arithmetic rules are dropped, the analogous coefficient is 1. The improvement concerns an upper bound, without asserting sharpness for actual numbers.

## 5. Learning only the restrictions needed for this bound

A second experiment starts with no forbidden windows. Solve the present optimization, test windows on its best periodic word, and add the first failing window to memory. Rebuild the states and the potential. The only arithmetic queries here ask whether a length-three or length-five window passes the two supplied local tests. A pass only means the test failed to exclude it. [Adaptive trace and certificate](data/adaptive.json)

| Round | States | Best period | Upper bound | Rejected window |
|---|---:|---|---:|---|
| 1 | 1 | 1 | 1 | 111 |
| 2 | 3 | 112 | 5/6 | 112 |
| 3 | 3 | 113 | 7/9 | 11311 |
| 4 | 5 | 11312 | 23/30 | 121 |
| 5 | 6 | 114 | 3/4 | 11411 |
| 6 | 8 | 11313 | 11/15 | none |

The adaptive procedure never needed to store the restriction 211. It used 18 distinct probes during fitting. The subsequent audit enumerated the full window space of 1,088 candidates, checked the smaller machine's transitions and matched the same optimal rate. This counts local tests only. It excludes solving the repeated optimizations, so it is not a runtime comparison. The tests, reward, period budget and update rule were supplied. The learner chose which missing restrictions to acquire and constructed the state spaces and rational bounds. No recursive improvement of that update rule is demonstrated.
