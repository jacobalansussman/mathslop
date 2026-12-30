# A lower bound for the rank between bounded groups of prime powers

**Jacob Sussman** · AI-assisted proof draft for review

[Escape, Theorem 10](Escape.pdf) studies one group of primes with a rank-one matrix of external valuations. [RankOne](RankOne.md) shows how its large rows can be arranged when the exponents grow. Here we allow **any ranks in the individual groups** and count all their exterior rows together. We assume the rational logarithmic frame inequality [(F)](Jets.md#2-the-exact-height-input), a [height input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) whose proof we have not audited.

## 1. The result

Suppose $N$ is odd and perfect. Write $L=\log N$, $E$ for the unique prime of odd exponent and, for each prime $p\mid N$,
$$
          a_p=v_p(N),\qquad W_p=a_p\log p,\qquad
          S_p=1+p+\cdots+p^{a_p}.
$$
Call the primes other than $E$ ordinary. Fix a positive integer $b$. Partition the ordinary primes in any way into blocks with at most $b$ members. With a row for each ordinary $p$ and a column for **every** prime $q\mid N$, including $E$, form
$$
       C_{pq}=\begin{cases}
        0,&q\text{ is in the block of }p,\\
        v_q(S_p),&\text{otherwise}.
       \end{cases}
          \qquad r=\operatorname{rank}_{\mathbb Q} C .
$$

**Theorem 1.** Assume (F). Uniformly in $N$ and the partition,
$$
       \boxed{\log\omega(N)\ll_b 1+r.}
 \tag{1}
$$
Here $\omega(N)$ counts the distinct prime factors of $N$. More generally, for any $k$ disjoint nonempty sets of at most $b$ ordinary primes, using just their rows and zeroing only within each set, we have $\log k\ll_b 1+r$. The same count applies to larger sets if each has a terminal strongly connected component of size at most $b$ in its internal graph. Indeed we can take those components alone, since their rows have no factors elsewhere in their own sets.

There is no assumed bound on any exponent, the number of blocks or the number of primes in one divisor sum. In particular $\log\log L\ll_b 1+r$ by [Escape, Lemma 7](Escape.pdf) with all prime powers excepted, or the elementary argument in Section 6. The constants need not be effective. We use natural logarithms.

One consequence concerns separators. In the undirected graph on the ordinary primes join $p$ and $q$ if either $q\mid S_p$ or $p\mid S_q$. If deleting $s$ vertices leaves components of size at most $b$, take those components and singleton blocks for the deleted vertices. The nonzero entries of $C$ are covered by $s$ rows and $s+1$ columns. Thus (1) holds with $2s+1$ replacing $r$.

Our main estimate on high exponents is stronger than a statement about bounded rank.

**Theorem 2.** Under (F), for each $\eta>0$ there exist $A,K$ depending only on $b,\eta$ such that
$$
      \#\{G:\ G\text{ a block with }\max_{p\in G} a_p>A\}
                         \ \le\ K\exp(\eta r).
 \tag{2}
$$
This also holds for a subcollection of blocks with $r$ the rank of just their rows, keeping the same columns. In particular if there are $k\to\infty$ disjoint blocks, each of rank one with an internal predecessor at every vertex, their collective rank divided by $\log k$ tends to infinity. Indeed for any fixed $A$ only boundedly many of these blocks can have exponents at most $A$ by [Exit, Theorem 1](Exit.md) with unit remainders. For this application use the primitive column direction as in [RankOne, Section 1](RankOne.md). The internal columns satisfy the upper bounds by perfection. Every nonempty subset misses some required copy internally, since otherwise its product of components divides its own divisor sum, though its abundancy is strictly between one and two. Apply (2) with arbitrarily small fixed $\eta$.

## 2. A packing argument in the row space

For probability vectors $u,v$ on the column set put
$$
          I(u,v)=\sum_q\min(u_q,v_q)
                     =1-\tfrac12\|u-v\|_1 .
$$

**Lemma 3 (unconditional).** Given $\eta>0$ there are $\delta>0$ and $K_0$ such that a list of probability vectors in a real subspace of dimension $r$ with $I(u,v)\le\delta$ between distinct list positions has length at most $K_0\exp(\eta r)$.

**Proof.** Take a large even integer $h$ and $\delta=1/(4h)$. From a list of length $m\ge2h$, choose $h$-element subsets with pairwise intersections of size at most $h/2$. A greedy selection produces at least $c_h m^{h/2}$ such subsets, since at most $O_h(m^{h/2})$ candidates sharing at least $h/2$ indices are removed at each choice.

Average the vectors on each subset. Two such averages have overlap at most $1/2+h\delta\le3/4$. Indeed the common terms contribute at most $1/2$ and the remaining overlap is bounded by the sum over all cross pairs divided by $h$, using $\min(\sum_i a_i,\sum_j b_j)\le\sum_{i,j}\min(a_i,b_j)$ for nonnegative entries. Thus the averages are at distance at least $1/2$ in the unit ball. Comparing the volumes of disjoint open balls of radius $1/4$ with the ball of radius $5/4$ in this subspace gives $c_h m^{h/2}\le5^r$. Choose $h$ so $2\log5/h\le\eta$, and absorb the shorter lists into the constant. $\square$

For each nonzero row define its exterior product and probability vector
$$
              T_p=\prod_q q^{C_{pq}},\qquad
                 u_{p,q}=C_{pq}\log q/\log T_p .
$$
These vectors still span dimension $r$ over $\mathbb R$, by diagonal rescaling and equality of real and rational ranks for rational matrices.


## 3. Finding separated rows

For a zero row set $T_p=1$. We use [Jets, Lemma 4](Jets.md#4-a-bound-for-exterior-radicals) for any set $D$ of at most $b$ ordinary primes,
$$
           \sum_{p\in D} W_p\le C_b\left(1+
                \sum_{q\notin D:\ q\mid\prod_{p\in D} S_p}\log q\right).
 \tag{3}
$$
The internal column bounds needed there hold by perfection. Use $C_b\ge1$ and set $\epsilon=1/(4bC_b)$.

**Proof of Theorem 2.** Fix the overlap bound $\delta$ of Lemma 3. Fix an integer $B\ge2$. Consider blocks having all exponents either below $B$ or at least $M>B$, and having at least one exponent at least $M$. Take a root $p$ with maximum weight $H=W_p$ among the latter. Choose $M>1/\epsilon$ and $M\log 3\ge4C_b$.

Within this block start with $p$ and repeatedly follow arrows $x\to y$ where $y\mid S_x$ and $\log y\ge\epsilon H$. Call the resulting set $D$. All newly reached vertices have exponent below $B$ by maximality of $H$. Along a simple path of length at most $b-1$, the estimate $\log S_x\le 2W_x$ shows that all nonroot vertices reached have $\log y\asymp_{b,B} H$. Every target in the same block outside $D$ receiving a factor from $D$ has log size less than $\epsilon H$. Consequently (3) gives
$$
          H\le C_b\left(1+b\epsilon H+
                        \sum_{x\in D}\log\operatorname{rad} T_x\right).
$$
Select a row $x\in D$ with $\log T_x\ge\log\operatorname{rad}T_x\ge H/(2bC_b)$. It also has $\log T_x=O_{b,B}(H)$.

For sufficiently large $M$ depending only on $b,B,\delta$, selected rows from any two distinct blocks of this type have overlap at most $\delta$. Otherwise take violating pairs with $M\to\infty$, using simple paths to the selected rows. Pass to subsequences fixing the path lengths, all nonroot exponents and the limiting ratio of the two scales in $[0,\infty]$. We can use [Branches, Theorem 1](Branches.md). Indeed the starting power $Y=p^{a_p+1}$ has log size comparable with $H$, growing exponent and $S_p\mid Y-1$. The later vertices on the path are divisors of successive outputs with log sizes comparable with $H$ and fixed even exponents. The selected $T_x$ divides the final output, including for an empty path.

For comparable scales the root primes are distinct. Part (2) of that theorem gives
$$
     I(u_x,u_{x'})\le
       \frac{\log\gcd(T_x,T_{x'})}{\min(\log T_x,\log T_{x'})}=o(1).
$$
If $H=o(H')$, the support of $T_x$ has log radical $o(H')$. Part (1) of the same theorem bounds the full valuation weight of $T_{x'}$ on that support by $o(H')$. Dividing by $\log T_{x'}$ bounds the overlap by $o(1)$. The opposite case follows by interchanging the blocks.

Both outcomes contradict the prescribed overlap. Now take $B_0=2$ and $B_{j+1}=M(B_j)$ as just obtained for $0\le j<b$. A block with a member of exponent at least $B_b$ misses at least one of the $b$ intervals $[B_j,B_{j+1})$. Assign each such block to one missed interval. Lemma 3 applies within each class, giving (2) with $A=B_b-1$ and $K=bK_0$. $\square$

## 4. A uniform count within one range of sizes

This section and the next are independent of (F). We write $S_a(X)=\sum_{j=0}^a X^j$. For a vector $v$ and an integer vector $u$, write $v^u=\prod_i v_i^{u_i}$.

**Lemma 4 (unconditional).** Fix $d\ge1$, positive even integers $a_i$, and a nonnegative integral matrix $M$ of size $d$. Require that the directed graph with arrows $i\to j$ for $M_{ij}>0$ be strongly connected, allowing a singleton, and
$$
             m_j:=\sum_i M_{ij}\le a_j
                 \quad\text{for all }j,\qquad
                 m_j<a_j\quad\text{for some }j .
$$
Fix $0<c<C$. Let $G$ be any finitely generated multiplicative subgroup of $\mathbb Q_{>0}$ of rank $r$. For each $H>0$ there are at most $\exp(O(1+r))$ tuples of positive integers $x_i$ satisfying
$$
 \begin{aligned}
             cH&\le\log x_i\le CH,\\
             S_{a_i}(x_i)&=T_i\prod_j x_j^{M_{ij}},
                   \qquad T_i\in G\cap\mathbb Z_{>0}.
 \end{aligned}
 \tag{4}
$$
The constant depends only on the fixed data. In particular it is independent of $H$ and of the number of prime divisors in generators of $G$.

**Proof.** Set $Q=\operatorname{diag}(a)-M$. The matrix $M\operatorname{diag}(a)^{-1}$ has column sums at most one, and in its column evolution every vertex can reach a deficient column by strong connectivity. A common power therefore has all column sums strictly below one. This proves invertibility of $Q$ by the geometric series. Put $D=|\det Q|\ge1$.

For each tuple of outputs $T$ define $U$ by $\log U=Q^{-1}\log T$ on column vectors of real logarithms. Then
$$
 Q(\log x-\log U)=-g,\qquad
              g_i=\log(1+x_i^{-1}+\cdots+x_i^{-a_i}).
$$
Thus $\log U_i=\log x_i+O(e^{-cH})$. It suffices to work for large $H$, since bounded $H$ gives boundedly many tuples by size. As in [Exit, Section 4](Exit.md), there are fixed convergent power series $f_i$ at zero, with $f_i(0)=1$, such that
$$
                x_i=U_i f_i(U_1^{-1},\ldots,U_d^{-1}).
$$
Indeed with $w_i=1/U_i$ the equations for $f$ are
$$
         \sum_{j=0}^{a_i} w_i^j f_i^{a_i-j}
                          =\prod_l f_l^{M_{il}} .
$$
The Jacobian at $w=0$, $f=\mathbf1$ is $Q$, and the actual $x_i/U_i$ tend uniformly to one. The analytic implicit function theorem gives the assertion. Truncate every series at a fixed total degree $J$ with $(J+1)c>C+3$. The errors in $x_i$ are $O(e^{-2H})$.

### Getting rational coordinates

First partition the output tuples according to the classes of all $T_i$ modulo $G^D=\{u^D:u\in G\}$. There are at most $D^{dr}$ choices since $G$ is free abelian. Inside each class, measure distances by the norm on log-weighted valuation vectors,
$$
           \operatorname{dist}(T,T')=
                     \sum_{i,q}|v_q(T_i/T'_i)|\log q .
$$
These vectors lie in dimension at most $dr$, in a ball of radius $C_1 H$ by (4) and integrality of $T_i$. Fix a small constant $\rho>0$. A maximal $\rho H$-separated set has size at most $(1+2C_1/\rho)^{dr}$ by comparing volumes as in Lemma 3. Assign each tuple to a representative $T^0$ at distance at most $\rho H$.

Within each resulting class let $\alpha_i=U_i/U_i^0$. Every $\alpha_i$ belongs to $G$, because all $T_i/T_i^0$ are $D$th powers in $G$ and $DQ^{-1}$ is integral. Each has rational log height $O(\rho H)$ by the norm bound. Writing $e_i$ for the $i$th coordinate vector, our truncations give
$$
 x_i=\sum_{|l|\le J} c_{i,l}(U^0)^{e_i-l}\alpha^{e_i-l}
                         +O(e^{-2H}).
 \tag{5}
$$
Here $l$ ranges over nonnegative multi-indices. The coefficients multiplying the $\alpha$-monomials are common to the class, though they need not be rational.

### Making the interpolation exact

For fixed $i$ take the rational matrix $V$ with a row for each solution in the class and columns $\alpha^{e_i-l}$ from (5). Its rank $t$ is bounded in terms of $d,J$. Choose $t$ independent columns. Append the column of integers $x_i$ and consider any $(t+1)$-row minor of the resulting matrix. The truncated sum in (5) lies in the real span of the chosen columns. Subtracting it from the last column bounds the absolute determinant by
$$
                      O(\exp(-2H+O(\rho H))).
$$
Its denominator is at most $\exp(O(\rho H))$ by clearing the bounded number of rational entries in the first $t$ columns. The last column was integral before subtraction. Choose $\rho$ sufficiently small in terms of the fixed data. All these minors vanish for large $H$. This holds also as a rank statement if the matrix has only $t$ rows. The column of $x_i$ therefore lies in the rational span. For each $i$ there is a rational Laurent polynomial $F_i$ supported on the exponents in (5) with
$$
                       x_i=F_i(\alpha)
 \tag{6}
$$
exactly throughout the class. There is no bound required on the heights of its coefficients.

## 5. Unit equations and the possible families of solutions

With $Q_i$ the $i$th row of $Q$, substitute (6) into (4). At each solution, $Z=\alpha$ is a common zero of
$$
         S_{a_i}(F_i(Z))-T_i^0 Z^{Q_i}
                            \prod_j F_j(Z)^{M_{ij}}.
 \tag{7}
$$
After collecting terms, the number of monomials in each Laurent polynomial is bounded in terms of the fixed data. Ignore polynomials identically zero. For each solution split the terms of each remaining equation into minimal nonempty vanishing subsums. There are boundedly many possible partitions.

In each subsum divide by the negative of one term. This gives a linear equation with right side one and nonzero rational coefficients in monomial ratios $\alpha^{u-v}$ for exponents $u,v$ in that subsum. The ratios as a tuple lie in the monomial image of $G^d$, a group of rank at most $dr$. No nonempty subsum on the left vanishes, by minimality. For two terms before division the ratio is determined. Otherwise [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2), over $\overline{\mathbb Q}$, gives at most
$$
                         \exp((6n)^{3n}(dr+1))
$$
possible ratio tuples for $n$ terms on the left. The uniformity in the coefficients is essential. There are at most $\exp(O(1+r))$ combined lists of ratios and partitions.

We show that for each list attained, the differences $u-v$ across all its subsums span $\mathbb Q^d$. This proves the count because the ratios then determine the positive coordinates $\alpha$ by taking real logarithms, and (6) recovers $x$.

Otherwise take nonzero $k\in\mathbb Z^d$ orthogonal to all these differences and an actual solution $\alpha_0$. Each subsum still vanishes at $Z_j=\alpha_{0,j}t^{k_j}$ for every $t>0$. Thus all of (7) hold identically on this curve, including any equations that were ignored. Put $X_i(t)=F_i(Z)$ there. These are real Laurent polynomials with $X_i(1)>0$. Since $a_i$ is even, $S_{a_i}$ is strictly positive on the real line. In particular $X_j$ cannot vanish for $t>0$ if $m_j>0$.

Multiply (7) in equality form and take absolute values. We obtain
$$
             \prod_j \frac{S_{a_j}(X_j(t))}{|X_j(t)|^{m_j}}
                  =C_2\,t^{\sum_j(a_j-m_j)k_j},\qquad C_2>0,
$$
with zeroth powers interpreted as one. Each factor is bounded below by a positive constant, by positivity and the limits at zero and infinity. The exponent on the right must vanish, so each factor is bounded above too. For a deficient column $m_j<a_j$, this bounds $X_j$ on $0<t<\infty$, making it a constant.

If $X_i$ is constant, its equation forces each $X_j$ with $M_{ij}>0$ to be a Laurent monomial. Indeed their product with multiplicities is a unit in the real Laurent polynomial ring, whose units are exactly the nonzero monomials. Since $m_j>0$ the upper bound on its factor also keeps $|X_j|$ away from zero for all positive $t$. Thus this monomial is constant. Propagating from a deficient column by strong connectivity makes all $X_i$ constant. Then (7) gives $Qk=0$, impossible. This proves the spanning claim, including for a singleton.

Multiplying by the number of classes in Section 4 proves Lemma 4. $\square$

## 6. Counting the blocks

**Proof of Theorem 1.** Take the $k$ disjoint sets in the more general assertion. Use (2) with $\eta=1$, so we need only count blocks with all exponents at most a fixed $A$ depending on $b$. For each such block choose one terminal strongly connected component of its internal graph. Its vertices $x_i$ satisfy (4) with
$$
      a_i=a_{x_i},\qquad M_{ij}=v_{x_j}(S_{x_i}),\qquad T_i=T_{x_i}.
$$
The last equality follows from terminality inside the block. Take $G$ to be the group generated by all exterior products of the selected $k$ blocks. Its rank is $r$ by prime factorization. There are only boundedly many choices for $a,M$, as column sums are bounded by the corresponding exponents. At least one column is deficient by the proper unitary divisor argument of Section 1.

Write $s=\max_i\log x_i$ for a chosen component. Every internal arrow satisfies $\log x_j\le(A+1)\log x_i$, so
$$
              \min_i\log x_i\ge (A+1)^{1-b}s.
$$
By (3) on this component, for sufficiently large $s$ there are constants $c_3,C_3>0$ depending only on $b$ with
$$
       c_3s\le\log\operatorname{rad}\prod_i T_i
                       \le\sum_i\log T_i\le C_3s .
$$
Components with smaller $s$ occur only boundedly many times since their primes are disjoint.

Choose $R>1+C_3/c_3$. Successively take the smallest remaining large $s$ and remove all components with log sizes in $[s,Rs]$. Each new chosen component has some prime in its exterior outputs absent from all previously chosen components' exterior outputs. Indeed the sum of all the previous log radicals is at most $C_3s/(R-1)<c_3s$. Taking a row containing that prime gives a new independent row by a triangular minor. There are therefore at most $r$ ranges. Within each one Lemma 4 applies with $H$ its lower endpoint, $c=(A+1)^{1-b}$ and $C=R$. Every tuple counts at most one chosen component by disjointness. Summing over the ranges, patterns and high-exponent blocks gives $k\le\exp(O_b(1+r))$. For a partition, $\omega(N)\le1+bk$. $\square$

For completeness put $m=\omega(N)$ and $R=16(m+1)$. Among the $2m+1$ intervals $(s,Rs]$ with $s=R^j$, $0\le j\le 2m$, some interval avoids all $\log p,W_p$. In the identity $\prod_p S_p/p^{a_p}=2$ retain the factors with $W_p\le s$ and replace each remaining factor by $p/(p-1)$ if $\log p\le s$ and by $1$ otherwise. The resulting rational has denominator at most $e^{ms}$. If there is any replacement it cannot be two. With a factor $p/(p-1)$ the 2-adic valuation is at most zero since the unmodified factors together have 2-adic valuation at most one. With only replacements by one, the product strictly decreased. Yet each change costs at most $2e^{-Rs}$ and all factors are below two. The difference is at most $m2^m e^{-Rs}<e^{-ms}$, impossible. Hence $L\le m R^{2m}$ and $\log\log L\ll 1+\log m$.

## 7. Scope

The bounded-exponent count within one range uses the classical finite-rank unit equation theorem and no conjectural height estimate. We use (F) both to bound the number of ranges and to handle unbounded exponents. The argument imposes no restriction on how many different primes can occur in a single exterior output. It allows large ranks and large connected components. We have no opposing upper bound on the rank that would contradict (1), and this does not establish finiteness or nonexistence. This draft has not been formally verified or peer reviewed.
