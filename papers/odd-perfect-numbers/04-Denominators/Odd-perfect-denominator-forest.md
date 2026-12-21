# Counting and searching possible denominator exceptions

Research draft · 20 December 2026

## Scope

For $m>1$ odd with $I(m)=\sigma(m)/m=U/D<2$ in lowest terms and $4\nmid\sigma(m)$, put $R=\operatorname{rad}(m)$, $H=m/R$. Consider violations $H>C D^b$ with $b\ge3$ and $C\ge1$. Call an input reduced here if no $q\parallel m$ divides $D$. This is an extra condition beyond expressing the fraction in lowest terms.

The first three sections use elementary arguments. The fourth uses a height inequality as a hypothesis. The last section gives an obstruction to extending that inequality by discarding its exceptional sets. None proves there are no odd perfect numbers.

## 1. Where the search can start

Use vertices $p\mid m$, with $a_p=v_p(m)$, and draw $p\to r$ if $r\mid m$ and $r\mid\sigma(p^{a_p})$. No vertex points to itself. A source component is a strongly connected component with no incoming arrow from another component.

For such a component, write $s=\prod_{p\text{ in component}}p^{a_p}$. Since no prime of $s$ divides $\sigma(m/s)$,
$$
D(s)=\prod_{p\mid s} p^{v_p(D)}.
$$
This exceeds 1 because $1<I(s)\le I(m)<2$. So every source component contains a divisor of $D$ that is prime. The graph obtained by contracting the strongly connected components is acyclic, hence every vertex can be reached from the primes of $D$. This proof also explains why the algorithm must use deficiency. For an odd perfect number the full graph is strongly connected, since a proper source would be a deficient divisor with integer abundancy.

If $q\parallel m$ and $q\mid D$, then $s=m/q$ satisfies $q\nmid\sigma(s)$ and
$$
D(s)/D=\gcd(s,(q+1)\sigma(s))/(q\gcd(s,\sigma(s)))\le(q+1)/(2q)<1.
$$
Here the factor 2 is unavailable to the gcd because $s$ is odd. Since $H(s)=H(m)$, any violation gives a smaller violation. Both deficiency and the condition on $\sigma$ pass to this full-component deletion. Thus it suffices to test the reduced inputs for the universal bound. This step need not preserve special restrictions on $U$. Our tests below apply to all allowed numerators.

## 2. A quantitative bound on the starting primes

Choose the least prime $p$ in each source component and let $B$ be their product. Starting at those primes also reaches the entire graph. Then
$$
B\le D,\qquad B^{b+1}\le RD^b,\qquad
\boxed{ B^{b+3}\le RD^b\quad\text{on reduced inputs}. } \tag{1}
$$
The first two inequalities follow by taking products over sources. For the last it suffices to prove $R(s)D(s)^3\ge p^6$ for each source, and multiply by $D^{b-3}$. Three or more vertices give $R(s)\ge p^3$. On a singleton, $D(s)=p^{a_p}$, where $a_p\ge2$ on reduced inputs.

### The two-vertex calculation

Let $s=p^a q^c$ with odd primes $p<q$. Suppose $pqD(s)^3<p^6$. Then $D(s)<p^{4/3}$, so $D(s)$ equals $p$ or $q$. Each vertex supplies the other because the component is strongly connected. An exponent of 1 can only occur at a prime absent from $D(s)$. Exponents are even or 1 modulo 4.

**Case $D(s)=p$.** If $c=1$, then $a\ge2$, $p^{a-1}\mid q+1$ and $q\mid\sigma(p^a)$. Thus $q\ge2p^{a-1}-1$. The odd integer $\sigma(p^a)/q$ is $-1$ modulo $p$, so is at least $2p-1$. Their product exceeds $3p^a/2$, impossible.

When both exponents are at least 2, $p I(s)$ must be an integer. If $q=p+2$, then
$$
1+2/p<I(s)<1+3/p.
$$
For the lower bound use $1/p^2+1/q^2>2/(pq)$, and for the upper bound use $pq/((p-1)(q-1))$. If $q\ge p+4$ and $(p-2)(q-1)>p^2$, the same upper bound gives $1+1/p<I(s)<1+2/p$. The only remaining prime pair is $(3,7)$, where $(13/9)(57/49)>5/3$ and $I(s)<2$. These intervals all exclude the requisite integer.

**Case $D(s)=q$.** We have $q<p^{5/4}$, $p^a\mid\sigma(q^c)$ and $q^{c-1}\mid\sigma(p^a)$. Here $c\ge2$ and $a=1$ would imply $q\le p+1$. If $a,c\ge4$, write $U_s=qI(s)$ and consider the positive integer
$$
pq^2-(p-1)(q-1)U_s
=pq^2[1-(1-p^{-a-1})(1-q^{-c-1})]<2p^{7/2}/p^5<1.
$$
If $a\ge4,c=2$, then $p^4\le\sigma(q^2)<3p^{5/2}/2$, impossible. If $a=2,c\ge4$, then $q^3\le\sigma(p^2)<3p^2/2$, also impossible.

This leaves $a=c=2$. Put $k=(p^2+p+1)/q$. Then $1\le k\le p-2$ since $q\ge p+2$ and $k$ is odd. From $p^2\mid q^2+q+1$, multiply by $k^2$ and reduce modulo $p^2$. It follows that
$$
p^2\mid k^2+k+1+(k+2)p.
$$
The right side is positive and at most $2p^2-3p+3<2p^2$, so it equals $p^2$. Thus $k\mid p^2-2p-1$ and $k\mid p^2+p+1$, hence $k\mid3p+2$ and $k\mid7$ by reducing $9(p^2+p+1)$. The cases $k=1,7$ give quadratic equations in $p$ with nonsquare discriminants 21 and 309. This proves (1).

### Counting consequence with no bound on the number of factors

For fixed $b,C$, the number of violations up to $X$ is at most
$$
X^{1/(b+1)+O(1/\log\log X)}
$$
and the number of reduced violations is at most
$$
\boxed{ X^{1/(b+3)+O(1/\log\log X)}. } \tag{2}
$$
For the cubic bound these leading exponents are $1/4$ and $1/6$. The latter applies to any divisibility-minimal failure. Rarity alone cannot exclude a single failure.

Here are encoding details to handle unbounded dimension. Set $L=\log X$, $y=L/(\log L)^2$ for large $X$. Record $B$, which by (1) has at most $(X/C)^{1/(b+3)}$ possibilities on reduced inputs. Use the weaker power otherwise. List every prime $\le y$ with its exponent, including 0. Each exponent has $O(L)$ possibilities, so this list costs $O(L/\log L)$ bits.

Begin a deterministic queue with the union of these known positive bases and the factors of $B$, in increasing order. For each large base removed from the queue, read its positive exponent in unary. Their sum is at most $L/\log y$. On processing any vertex $p$, compute the distinct prime factors of $\sigma(p^{a_p})$ greater than $y$ in increasing order. Read one bit for each to indicate membership in $m$, appending any newly discovered members. The total number of such bits is bounded by $\log\sigma(m)/\log y\le (L+\log 2)/\log y$, counting repeated appearances in different divisor sums separately. Reachability proves decoding is complete. Thus each $B$ has at most $2^{O(L/\log L)}$ completions. This gives (2) and, starting instead from the primes of $D$, also gives $X^{O(1/\log\log X)}$ possibilities for a prescribed denominator alone in the deficient family. For context see [Pollack, §1.1, on Wirsing's reconstruction for a prescribed ratio](https://www.pollack-math.net/gcdnsigmasequel.pdf). No claim of novelty.

## 3. Exact finite search

For any violation with $m\le X$, put $Y=\lfloor(X-1)/C\rfloor$ for integer $C$. Then
$$
\operatorname{rad}(D)D^b\le RD^b\le Y,\qquad 3\le D\le (Y/3)^{1/b}.
$$
The lower bound uses oddness and $1<I(m)<2$. A radical sieve iterates over this finite range. For every full component $w=p^a$, with $f=\sigma(w)$, the identity $D\sigma(m)=Um$ implies $f\mid U(m/w)$ since $\gcd(f,w)=1$. Thus $w^2<2DX$.

For a partial selection $n$ of complete components record $s=\sigma(n)$, $R_n=\operatorname{rad}(n)$, and the signed valuations of $Ds/n$. Keep an excluded set containing 2. All primes of $D$ must be included first. Afterwards branch on a prime of positive valuation outside the included and excluded sets. Exclude it, or include it with each possible full exponent. Use the largest eligible prime first. Every valid strict extension must eventually offer such a prime by reachability. An arrow into a new prime contributes a positive valuation since its base has not yet been selected. No ordering restriction on the sizes of later discoveries is imposed.

The pruning rules in verify_denominator_forest.py follow from the following facts.

* Positive valuations of $Ds/n$ at already selected or excluded primes force a divisor $h$ of $U$. Future components cannot cancel them. Thus $h<2D$ and $\gcd(h,D)=1$.
* A remaining prime of $D$ requires at least its current positive valuation as its exponent, since $U$ is coprime to $D$. In the reduced search it also needs exponent at least 2. Their minimum product and radical give size checks.
* Test $n$ itself for a violation before ruling out strict extensions. Any strict extension has $Ds/n<U<2D$, so the next multiple of $h$ above $Ds/n$ must be less than $2D$.
* On adding $w$, $f/\gcd(f,n)$ divides $U m/(nw)$, giving $nw(f/\gcd(f,n))<2DX$. Abundance and the parity test on divisor sums can only worsen on extension.
* The code uses SymPy to propose factorizations, multiplies each back, and checks primality recursively. For a proposed prime $p\ge10000$ and every prime $q\mid p-1$ there is a witness with $a^{p-1}=1\pmod p$ and $\gcd(a^{(p-1)/q}-1,p)=1$. Modulo each prime divisor of $p$ these witnesses force the full $q$-part of $p-1$ into the group order for every $q$. Only $p$ itself can be that divisor. Smaller primes use trial division.

**Finite results.** These are reproducible computer-assisted checks, subject to review of both the proof and its implementation. Counts are recursive states, not the number of integers in the interval. Different states can have the same $n$.

| Exponent | Constant | Range | Mode | Denominators | States | Violations |
|---|---:|---:|---|---:|---:|---:|
| 3 | $10^{16}$ | $m\le10^{36}$ | Reduced | 57,799 | 15,556,434 | 0 |
| 3 | $10^{16}$ | $m\le10^{36}$ | Full | 57,799 | 19,774,027 | 0 |
| 5 | $10^{22}$ | $m\le10^{50}$ | Reduced | 25,262 | 16,934,114 | 0 |

Run with Python 3 and SymPy. The recorded environment used Python 3.12.16 and SymPy 1.14.0.

```
python verify_denominator_forest.py
python verify_denominator_forest.py --full
python verify_denominator_forest.py --quintic --power 50
```

The runs include positive controls. An independent divisor sieve over every odd $1<m\le500000$ with threshold $H>D^3/100000$ found exactly the same sets as the search, 23 violations on the full domain and 10 on reduced inputs. The two main cubic modes share code. They test the effect of deleting a lone denominator prime. The earlier verify_overlap.py also passed with its direct recurrence option, including the local checks through the cutoff 1600.

None of these bounds on $m$ excludes a hypothetical perfect number. The deletions from the fifth-power reduction are already larger than $10^{749}$.

## 4. Conditional control even on exceptional tuples

Use the product height inequality (V) in [Sums of powerful numbers and canonical heights of rational maps, §2.1](https://hexagonmath.org/pdf/2612.01710v1), which cites OpenAI's Vojta preprint. As in Odd-perfect-Vojta-denominator.md, take this as a hypothesis. For each fixed $r$ and rational $0<\eta<1$, outside a proper algebraic set $Z_r$,
$$
(1-\eta)\sum_{i=1}^r\log t_i\le \log\operatorname{rad}\left(\prod_{i=1}^r t_i(t_i-1)\right)+C_r
$$
for rational integer coordinates greater than 1. Put $t_i=p_i^{a_i+1}$.

**Deduction.** Fix $k=\omega(m)$ and $\eta$. For every $m$ in the domain, including those whose full tuples are exceptional, one can select an ordered subtuple $I$ such that
$$
m_I=\prod_{i\in I}p_i^{a_i}\le K_{k,\eta} R D m^{2\eta}.
$$
Furthermore, every omitted coordinate is a root of a single nonzero polynomial in one variable, of bounded degree, determined by the selected tuple. Thus there are only boundedly many possible completions once that tuple is given. The selected tuple can be empty.

To see this choose a nonzero rational polynomial $G_r$ vanishing on the affine part of each $Z_r$. Put $P_k=G_k$. Descending in $r$, let $P_r=G_r$ times any nonzero coefficient of $P_{r+1}$ viewed as a polynomial in its last variable. Use $G_0=1$. Every $P_r$ is a nonzero polynomial. Starting at the empty tuple, append any unused coordinate with $P_{r+1}\ne0$ until this is impossible. At length $r<k$, nonvanishing of $P_r$ ensures $P_{r+1}(t_I,T)$ is nonzero as a polynomial in $T$. It vanishes on every unused coordinate. This argument matters because a specialization that gave the zero polynomial would yield no restriction.

If $r>0$, apply (V) to the selected tuple, on which $G_r\ne0$. With $R_I=\prod_{i\in I}p_i$,
$$
\operatorname{rad}\left(\prod_{i\in I}t_i(t_i-1)\right)
\le R\operatorname{rad}(U)\prod_{i\in I}(p_i-1)\le2RD R_I.
$$
Indeed $\prod_{i\in I}\sigma(p_i^{a_i})\mid\sigma(m)$, and all primes in $\sigma(m)$ outside $R$ divide $U$. Cancel $R_I$ against $\prod_{i\in I}t_i=m_I R_I$ in the height inequality and use $m_I R_I\le m^2$. This proves the bound with $K_{k,\eta}=2\exp(\max(0,C_1,\ldots,C_k))$. For $r=0$ the claim is immediate.

Consequently a violation $H>C D^b$ must have
$$
\prod_{i\notin I}p_i^{a_i}\ge \frac{H}{K_{k,\eta}D m^{2\eta}}>
\frac{C^{1/b}H^{1-1/b}}{K_{k,\eta} m^{2\eta}}.
$$
The power of $H$ is $2/3$ in the original problem and $4/5$ for the fifth power. A large product must therefore come from the algebraically constrained coordinates, up to the displayed losses. This gives a restriction on exceptional tuples, without an effective bound on those roots or an argument that they cannot be prime powers. The polynomials, degrees and constants may all depend on $k$.

## 5. Why a uniform shortcut fails

**Unconditional obstruction.** Even within the odd deficient squares with odd divisor sum, one cannot take $\eta=1/16$, drop the exceptional sets and replace $C_k$ by an error $o(k\log k)$ for all $k$. This concerns the intermediate height inequality. It gives no counterexample to either proposed denominator bound.

Let $S=\{p\text{ prime}: X^{3/5}<p\le X\}$, $R=\prod_{p\in S}p$, $m=R^2$ and $k=|S|$. Mertens' product theorem gives $I(m)\le\prod_{p\in S}(1-1/p)^{-1}\to 5/3$ for the upper bound. The inputs are therefore deficient for large $X$. Their divisor sums are odd. The prime number theorem gives $\log R\sim X\sim k\log k$. Write
$$
Q=\operatorname{rad}\left(\prod_{p\in S}p^3(p^3-1)\right),\qquad f(p)=p^2+p+1.
$$
All primes up to $X$ together contribute at most $(1+o(1))X$ to $\log Q$, including all factors of $p-1$. Also $\sum_{p\in S}\log f(p)=(2+o(1))X$. A positive fraction of this second sum has already been covered by the first.

Fix $0<\delta<1/2$ and let $Z=X^{1/2-\delta}$. For prime $q\equiv1\pmod3$ there are two nonzero roots of $f$ modulo $q$. The [Bombieri–Vinogradov theorem, Kedlaya's statement, Theorem 1](https://kskedlaya.org/18.785/bombieri.pdf) gives
$$
\sum_{\substack{q\le Z\text{ prime}\\ q\equiv1\ (3)}}\log q
\sum_{\substack{p\le X\text{ prime}\\ q\mid f(p)}}\log p
=2X\sum_{\substack{q\le Z\text{ prime}\\ q\equiv1\ (3)}}\frac{\log q}{q-1}+o(X\log X)
=(1/2-\delta+o(1))X\log X.
$$
The maximum-over-residues error is multiplied by at most $2\log X$. In switching from the von Mangoldt weights to primes, higher powers cost $O(Z\sqrt X\log^3 X)=o(X\log X)$. The last step is partial summation from the prime number theorem in the fixed progression $1\bmod3$. Removing $p\le X^{3/5}$ costs $O(X^{3/5}\log^2 X)$ because the inner sum of $\log q$ for a single $p$ is at most $\log f(p)$. Divide by $\log X$ to obtain a lower bound on the unweighted count of occurrences, still weighted by $\log q$.

Subtract these small primes once per occurrence from the full sum over $f(p)$ when bounding the contribution from primes above $X$. Taking $\delta$ arbitrarily small yields
$$
\limsup_{X\to\infty}\frac{\log Q}{X}\le\frac52,\qquad
\liminf_{X\to\infty}\frac{(45/16)\log R-\log Q}{k\log k}\ge\frac5{16}.
$$
Thus even a constant times $k$ as additive error cannot suffice uniformly without exceptions. But every $q\in S$ with $q\equiv2\pmod3$ is absent from all $f(p)$ by multiplicative order. Hence $\log D\ge(1+o(1))X$ by the prime number theorem in this progression. Since $H=R$, the cubic inequality holds here with room to spare.

Finite checks with `python verify_radical_obstruction.py`, placed beside verify_denominator_forest.py, gave the following. Gap means $(45/16)\log R-\log Q$. Signs, deficiency and the cubic comparison are checked by integer arithmetic. Decimal logs are for display.

| $X$ | $k$ | $\log Q/\log R$ | Gap | $\log D/\log R$ |
|---:|---:|---:|---:|---:|
| 10,000 | 1,175 | 2.072505 | 7,151.216 | 1.678247 |
| 100,000 | 9,424 | 2.043037 | 75,968.431 | 1.702412 |
| 1,000,000 | 77,949 | 2.031311 | 776,956.292 | 1.740610 |

## 6. Next proof obligations

1. Check the fifth-power reduction independently. It only needs the restricted numerator condition and is separate from the height calculations.
2. For $U=2p^{2a}$ with $p\nmid m$, every odd output besides $p$ is an internal hit and can never exceed the receiving exponent. Every nonempty subset of vertices must send at least one arrow outside the subset or to $p$. Otherwise the product of the chosen divisor sums would divide twice the chosen component product and have index strictly between 1 and 2, which is impossible. Bound the size of such a graph in terms of the total missing factors $D$.
3. For fixed dimension try to exclude large algebraic completions of the subtuple in §4 using the exact valuation capacities. For growing dimension, any uniform height estimate must account for a loss of the kind in §5, or use the small denominator hypothesis directly.
4. Neither the spectral estimate for high exponents nor the count in (2) rules out an isolated example. The reverse implication from absence of odd perfect numbers to Ore's conjecture is still open in these notes.
