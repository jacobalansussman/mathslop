# Strict capacity with up to two shared non-Fermat primes

SC24 · 22 December 2026 · Jacob A. Sussman’s odd-perfect-number project · AI-assisted proof draft for independent review

Call an odd prime **shared** if it divides the divisor sums of at least two different exact prime powers in a hypothetical odd perfect number $N$. Let $F$ consist of the shared Fermat primes (those with $f-1$ a power of two), and $M$ of the remaining shared primes. Write $a_x=v_x(N)$.

**Theorem.** For $|M|\le 2$, with arbitrary exponents,

$$
|F|\le\sum_{r\in M}(a_r-1).
$$

This removes the additive one from the general capacity bound of [RC22](Reciprocity-cuts-2026-12-22-RC22.md) in these cases. [FC23](Fermat-capacity-2026-12-22-FC23.md) proved the singleton exponent-two case. The companion project draft *Compatibility after recombination*, Theorem 2, treats arbitrarily many exponent-two shared non-Fermat primes by a different argument. We do not use that result. The only external Diophantine input here is the square case of Nagell–Ljunggren.

**More generally**, at equality in the old bound with $3\notin F$, if every $r\in M$ receives a payment from some member of $F$, then $|M|\ge28$. Section 4 gives a constant bound even without the latter hypothesis, on the portion of the support covered by the argument.

## 1. Equality leaves one outgoing choice

We recall the proof to specify exactly what can be combined. Let $S$ be the support, $q$ the Euler prime, $n_x=a_x+1$ and $G_L(x)=1+x+\cdots+x^{L-1}$. The parity of $\sigma(N)=2N$ gives exactly one odd exponent, with $a_q\equiv q\equiv1\bmod4$. All other primes will be called regular. For every odd prime $z$,

$$
\sum_{x\in S}v_z(G_{n_x}(x))=a_z.
$$

An edge $x\to z$ means a positive summand. It is active if the order of $x$ modulo $z$ exceeds two. A Fermat prime cannot receive an active edge since $4\nmid n_x$. For each divisor $d>2$ of $n_x$ the row needs a distinct active prime of order $d$ (cyclotomic argument in FC23, section 1). With $\tau$ the divisor count, counting active edges gives

$$
|S|-1+\sum_{x\ne q}(\tau(n_x)-2)+2(\tau(n_q/2)-1)
\le \#\{\text{active edges}\}
\le |S|-|F|-|M|+\sum_{r\in M}a_r.
$$

Suppose throughout that

$$
|F|=1+\sum_{r\in M}(a_r-1). \qquad (1)
$$

All inequalities are tight. Thus $a_q=1$, every regular row has odd prime length $L$ and one active target, and all unshared targets receive an active edge. Every $r\in M$ receives exactly $a_r$ active inputs of valuation one each. Inactive payments go only to $F$, so $(q+1)/2>1$ is supported there. A regular row has the form

$$
G_L(x)=L^\epsilon y^b,\qquad \epsilon\in\{0,1\}.
$$

Here $y$ is active, $b=1$ for a shared target and $b=a_y$ otherwise. An inactive payment requires $L\in F$ and $x\equiv1\bmod L$, with valuation exactly one by lifting. Every Fermat prime in $S$ belongs to $F$.

We will use two facts of FC23, recalled here.

* For $f\in F$, the row is exactly a prime $r_f=G_{n_f}(f)\in M$, with $r_f\equiv1\bmod3$.
* Neither this value nor $T(r_f)=(r_f^2+r_f+1)/3$ can equal $q$.

Indeed let $g$ be the least prime divisor of $(q+1)/2$. Then $2(g-1)\mid q-1$ since all its prime divisors are $1\bmod(g-1)$. Put $u=G_L(f)$ for odd $L>1$. It is $1\bmod3$, and $v_2(u-1)=v_2(L-1)+v_2(f+1)-1\le v_2(L-1)+1$. The map $T$ preserves this valuation and the residue $1\bmod3$. If either value equals $q$, then $g-1\mid L-1$, so $u\equiv1\bmod g$ (directly for $g=f$, otherwise use $g\nmid f-1$). This persists under $T$ and contradicts $q\equiv-1\bmod g$.

A Fermat source cannot pay an inactive factor. An unshared regular target would thus give a square. By [Bugeaud and Mihăilescu, Theorem NL(i), Math. Scand. 101 (2007), 177–178](https://journals.msp.org/mscand/article/download/659/658), the only odd-length square for bases greater than one and lengths greater than two is $G_5(3)=11^2$. But then $G_3(11)=7\cdot19$ has two active targets. This proves the facts and also rules out (1) for $M$ empty.

## 2. A missing slot at the return from 3

Exactly $|M|-1$ active inputs to $M$ come from outside $F$, by subtracting $|F|$ from $\sum a_r$. In particular if $1\le|M|\le2$, every $r\in M$ receives a Fermat input.

Suppose $3\in F$. Its return $r=G_L(3)$ is $4\bmod9$ and $1\bmod4$. No other Fermat source can supply this same prime. Indeed a Fermat prime $f>3$ is $1+2^{2^j}$ with $j\ge1$, hence $1\bmod4$ and either $5$ or $8\bmod9$. If $G_K(f)=r$, then $K\equiv1\bmod4$, excluding $K=3$. Since $K$ is prime, $K\equiv1$ or $5\bmod6$. For both possible bases the corresponding sums are $1$ or $7\bmod9$ by $f^6\equiv1\bmod9$ and $3\nmid f-1$. This excludes the collision.

Thus $a_r-1$ inputs from outside $F$ are required. For $|M|\le2$ this forces $|M|=2$, $a_r=2$, and uses the only such slot, at $r$. But $r$ itself supplies $3$ once and has active part

$$
T(r)=\frac{3^{2L-1}+1}{4}.
$$

This cannot equal $q$ by section 1. It cannot be a square, since $(2Y-1)(2Y+1)=3^{2L-1}$ would force the smaller coprime factor to be one. So the active output must occupy a slot in $M$ away from $r$, a contradiction. This avoids testing later iterates for squares.

## 3. A joint height and valuation estimate

Now assume (1) and $3\notin F$, allowing any number of shared primes. Begin a path at each $r\in M$. Follow active edges through unshared regular targets until reaching $M$ or $q$, excluding the endpoint. These paths partition the regular support outside $F$. Indeed each unshared regular vertex has a unique active predecessor, which cannot lie in $F$ by section 1. A cycle consisting only of such vertices is impossible. The product $P$ of their full components would divide $\sigma(P)$, whereas $1<\sigma(P)/P<2$ by multiplicativity and the missing Euler component. Finiteness and uniqueness now give the assertion.

Write a path as $x_0=r,\ldots,x_k$. At each $i<k$ the full output to $x_{i+1}$ is a square. The pure square exception requires 3, absent here. Hence for $m_i=x_i^{a_{x_i}}$,

$$
L_i=a_{x_i}+1\in F,\quad x_i\equiv1\bmod L_i,\quad
m_{i+1}=G_{L_i}(x_i)/L_i>m_i^{3/4}. \qquad (2)
$$

The last inequality uses $x_i>L_i$ and $a_{x_i}\ge4$. The terminal source $x_k$ need not satisfy (2).

Set $t_i=v_2(x_i-1)+v_2(a_{x_i})$. Then

$$
t_{i+1}\le v_2(m_{i+1}-1)=t_i-1. \qquad (3)
$$

The inequality follows by lifting for an even exponent. For the equality expand $G_L(1+u)-L$ with $u=x_i-1$. The linear term $\binom L2u$ has valuation $t_i-1$. For $2\le j\le L-1$, the coefficient $\binom L{j+1}$ is $L(L-1)\binom{L-2}{j-1}/(j(j+1))$. Since $v_2(j(j+1))\le j-1$ (only the even factor contributes), each higher term has valuation at least $t_i$. Division by odd $L$ preserves the valuation.

Choose one Fermat supplier $f$ for each path start that has one. These choices are distinct because each source has one active edge. For $r=G_K(f)$, $f\equiv1\bmod4$ gives $v_2(r-1)=v_2(K-1)$, so $m_0>f^{2^{t_0}}$. Use the indices

$$
h_0=t_0,\qquad h_i=v_2(m_i-1)\quad(i\ge1).
$$

By (3), $h_{i+1}=t_i-1\le h_i-1$. Combining this with (2) gives by induction

$$
\frac{\log m_i}{2^{h_i}}>(3/2)^i\log f.
$$

At each **interior** index $1\le i<k$, $a_{x_i}=L_i-1$ is a power of two. By lifting, $h_i=v_2(a_{x_i})+v_2(x_i-1)+v_2(x_i+1)-1\ge v_2(a_{x_i})+2$. Thus $2^{h_i}\ge4a_{x_i}$ and

$$
x_i> f^{4(3/2)^i}\ge f^{i+5},\qquad 1\le i<k. \qquad (4)
$$

This distinction matters for $x_i\equiv3\bmod4$. At the start the smaller index is needed to use the incoming equation. At subsequent vertices the larger one is available from the previous full payment. We have made no bound on the exponent of a terminal source.

## 4. A uniform residual requirement

Let $E$ consist of all vertices on paths with no Fermat supplier at their start, together with the terminal $x_k$ on each remaining path of positive length ($k\ge1$). For the complement of $E$ in $S$ we have the absolute bound

$$
\prod_{p\in S\setminus E}\frac p{p-1}
< C=\frac43\cdot\frac{13}{12}\cdot\frac{31}{30}\cdot\frac{128}{127}\cdot\frac{1000}{999}
=\frac{5158400}{3425571}.
$$

Here are the charges.

* The product over $F$ is less than $4/3$ by $\prod_{j=0}^b(1+2^{-2^j})=2(1-2^{-2^{b+1}})$ with the factor for 3 removed. Also $q\ge13$ since it is $1\bmod4$ and cannot be Fermat.
* For the chosen suppliers, $r_f\ge f^2+f+1$. A selected 5 costs at most $31/30$. For $f\ge17$ the sum of $1/r_f$ is less than $1/128$ by summing $2^{-2d}$ over multiples $d\ge4$ of four, where $f=2^d+1$. Use $\prod(1-u_i)\ge1-\sum u_i$.
* By (4) the sum of reciprocals of interior primes on those same paths is bounded by $\sum_{n\ge5}n^{-6}/(1-1/n)\le(5/4)(5^{-6}+\int_5^\infty t^{-6}dt)<1/1000$. Apply the same product inequality.

Since each finite prime-power abundancy is smaller than $p/(p-1)$, this forces

$$
\prod_{p\in E}\frac p{p-1}>\frac{3425571}{2579200}>1.32. \qquad (5)
$$

If every start receives a Fermat input, $E$ has at most $|M|$ members. Each is $1\bmod f$ for some Fermat prime $f\ge5$ by the order of its predecessor. Even the 27 smallest such primes together fail (5). The checker enumerates primes through 491, where only labels $5,17,257$ are possible, and multiplies exact fractions. This gives $|M|\ge28$ under the stated hypotheses. For the main theorem no enumeration is needed. With at most two starts, $(11/10)^2<1.32$ contradicts (5). Together with section 2 this proves the theorem.

## 5. What information survives

The method was motivated by the shared observations and common lifts in the project’s [Joint](../../recursive-atg/Joint.pdf) and [Lifts](../../recursive-atg/Lifts.pdf) drafts. The transfer is elementary. We require the input and output to describe the same prime power. For example $G_3(313)$ and $G_5(59)$ have valuations 2 and 1 at 181. Separate upper bounds of two both pass. A shared budget of two fails. The exact sum is a linear test if both contributions are retained. This is a counterexample only to independent capacity tests, and those two rows are not asserted to satisfy (1).

In (3) a decreasing index alone would allow arbitrarily long paths. The incoming height bound alone would permit arbitrarily large exponents. Their combination gives (4), then summation over distinct suppliers removes the dependence on the number of those paths. The inequalities use real logarithms only after exact integer divisibility has fixed the exponents. They are necessary conditions. There is one continuation per regular vertex under (1), and the proof never enumerates paths or forms an integer product of all shared large primes. The two scalar statistics can be unbounded in bit length. No algorithmic compression or complexity-class conclusion follows.

The remaining product in (5) is uncontrolled. A terminal may have a large exponent without a Fermat length, and a shared prime without a Fermat input need not have the initial height bound. The argument also leaves the general case with 3 shared and three or more members of $M$, and cases with slack in (1). A useful next test is whether incoming paths at a shared target can jointly replace the initial estimate when no Fermat source is available. This draft gives no general nonexistence proof, formal verification or priority claim.

## Reproduction

Run `python3 -B verify_SC24_20261222.py` with Python 3.10+ and assertions enabled. Compare stdout with the [log](Strict-capacity-2026-12-22-SC24.log). The code checks finite identities, the mixed-row example and the exact 27-prime comparison. The general proof requires independent mathematical review.
