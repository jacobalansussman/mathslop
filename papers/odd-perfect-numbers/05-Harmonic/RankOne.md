# When a rank-one exit can have only one source

**Jacob Sussman** · AI-assisted proof draft for review

Suppose a bounded group of ordinary prime powers has an internal predecessor at every prime. Form the matrix of valuations of its divisor sums at exterior primes. [Escape, Theorem 10](Escape.pdf) obstructs rank one for bounded exponents and finitely many primitive directions. [Exit](Exit.md) treats varying directions with bounded exponents. With unbounded exponents there are infinite families of local systems even with one exterior source. We show that under the logarithmic frame inequality **every sufficiently large rank-one system must have that shape**, and determine the full chain on the scale of its largest prime powers.

Throughout the arithmetic proof we assume the rational [frame inequality (F)](Jets.md#2-the-exact-height-input), a [source input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) whose proof we have not audited. The real polynomial calculation in Sections 3–4 and the examples in Section 6 are unconditional.

## 1. Statement

Write $S_a(X)=1+X+\cdots+X^a$. Fix $b$. Use at most $b$ distinct odd primes $x_i$ with arbitrary positive even exponents $a_i$. Assume
$$
 S_{a_i}(x_i)=P^{c_i}\prod_j x_j^{M_{ij}},\qquad
           1\le\sum_i M_{ij}\le a_j,\qquad \sum_i c_i>0 ,
 \tag{1}
$$
where $P>1$ is an integer coprime to the labels, and $c_i,M_{ij}$ are nonnegative integers. Write $H=\sum_i a_i\log x_i$.

The condition on exits is precisely rank one over $\mathbb Q$ for the matrix of valuations at primes outside the group. Indeed choose a primitive nonnegative integral vector on the ray of the nonzero columns. Each column is an integer multiple of it by Bézout. Put the exterior primes with these multiplicities into $P$. Conversely (1) gives rank one. Every group of ordinary primes of an odd perfect number with an internal predecessor at each vertex satisfies the column inequalities by exact balance.

**Theorem 1.** Assume (F). For $H$ sufficiently large in terms of $b$,
$$
                           \sum_i c_i=1 .
 \tag{2}
$$
In particular only one vertex can send any output outside, and the exterior valuation vector there is precisely the factorization of $P$. The exterior integer need not be prime or squarefree.

More precisely take $H\to\infty$, fixing the number of vertices, the limits $a_i\log x_i/H$ and, after passage to a subsequence, making each exponent constant or tending to infinity. Call the vertices with positive limit retained. After taking a further subsequence there is exactly one growing exponent among them, at a prime $p$. The retained vertices and the exterior parameter can be ordered, after a further subsequence, as
$$
                    p\longrightarrow z_1\longrightarrow\cdots
                    \longrightarrow z_k\longrightarrow P .
 \tag{3}
$$
The list of $z_i$ can be empty. These are **all** the arrows from the retained rows to the $z_i$ or $P$, each with multiplicity one. Other arrows into $p$ or into discarded primes are allowed. Their total logarithmic weight from the retained rows is $o(H)$. No discarded vertex can send to a $z_i$ or to $P$.

If $k>0$ the least prime factor of $n=a_p+1$ tends to infinity, and the ordinary lengths $a_i+1$ at $z_i$ for $i<k$ are prime eventually. Both rules apply also to a row pointing to $P$ if $P$ itself is prime.

If no vertices are discarded, the prime $p$ stays bounded on such a subsequence. We also bound the total weight of discarded vertices by $O_b(1+\log p)$.

## 2. Reduction to polynomials

By [Jets, Lemma 4](Jets.md) applied to (1), $\log P\asymp_b H$, since the exterior radical is supported on $P$, and $\log P\le H+b\log2$. In particular the $c_i$ are bounded. Fix them and the entries of $M$ in the fixed-exponent columns by passage to a subsequence. Every retained prime of fixed exponent has log size comparable to $H$, so no discarded row can supply it or $P$. It still receives a copy internally from the retained rows.

If all retained exponents were fixed, absorb the discarded factors in the retained equations into remainders of total log size $o(H)$ by the column bounds. Every nonempty subset of retained vertices misses at least one required copy internally. Otherwise the product of its prime powers divides its own divisor sum, though its abundancy is strictly between one and two for a bounded number of growing primes. [Exit, Theorem 1](Exit.md) with the retained internal matrix and common integer $P$ gives a contradiction.

By [One, Theorem 1](One.md), exactly one retained exponent grows, say $n-1$ at $p$. The total log weight sent to $p$ is $o(H)$, and the row at $p$ sends exactly one copy to a single $z_i$ or to $P$, after removing discarded factors. Between the retained fixed-exponent vertices the internal graph is acyclic. Otherwise take the vertices reachable from a cycle using only those fixed-exponent vertices, including the cycle. Each has a predecessor in the set. All its exits other than $P$ go to $p$ or discarded vertices, at total cost $o(H)$. Apply [Exit, Theorem 1](Exit.md) again, with the same unfilled-column argument. This is impossible.

If there are any $z_i$, all are therefore reached from the sole direct recipient of the $p$ row, which must be a $z_i$. Also every fixed-exponent vertex reaches $P$ in this graph with $P$ adjoined. Otherwise a sink would have only negligible output. Thus $P$ also lies downstream of the direct recipient.

We use the polynomial realization in [One, Sections 2–3, equation (4)](One.md). To specify the input exactly, the $p$ row has $S_{n-1}(p)=Rz_1$ for a positive integer $R$ of log size $o(H)$ when there is an ordinary direct recipient. For a sufficiently late specialization on the filter used there, the retained variables are nonconstant real polynomials of positive leading coefficient, preserving the factorizations and their multiplicities, with positive constants absorbing $p$ powers and discarded factors. The polynomial for $z_1$ is
$$
                       Z_1(t)=C(t^d-1),\qquad
                C=1/((p-1)R)\in(0,1/2] .
 \tag{4}
$$
Here the positive rescaling of the parameter absorbs $p^n$. Each fixed-exponent row is
$$
                  S_{a_i}(Z_i)=C_i V^{c_i}\prod_j Z_j^{M_{ij}}
 \tag{5}
$$
with $V$ representing $P$. This invokes the actual polynomial identities of [One](One.md), not just leading-term estimates. The empty list gives (3) directly.

On a graph as above, with a single source and terminal $V$, all variables are uniquely determined for positive solutions by prescribing $V$. Indeed work backwards, using strict increase of each $S_a$ for positive inputs. Every variable then increases strictly with $V$ among positive solutions. Thus the source value also determines the positive tuple. If $d$ is even, the source has equal values at $t$ and $-t$. All other variables have even degree since they occur on a right side of (5) and $S_a$ is strictly positive on the real line for even $a$. Both tuples are positive at large $|t|$, so every polynomial is even. Replace $t^2$ by a new variable and repeat until $d$ is odd.

## 3. Polynomial descent

**Lemma 2.** Let the graph of (5) be acyclic, with a unique source reaching all vertices, and every vertex reaching $V$. Assume all polynomials are nonconstant of positive leading coefficient, all $C_i$ are positive and all exponents $a_i$ are positive and even. Suppose the source polynomial has the form $Z=A t^d+B$, $A>0$, $d$ odd, and $F(Y)=S_a(AY+B)$ for its row satisfies $F'(0)\ne0$. Then the graph is a path with every edge of multiplicity one.

**Proof.** First $S_a$ has simple critical points with distinct critical values over $\mathbb C$. Indeed
$$
        (X-1)^2 S_a'(X)=aX^{a+1}-(a+1)X^a+1 .
$$
The right side has derivative $a(a+1)X^{a-1}(X-1)$ and neither 0 nor 1 is critical for $S_a$. At a critical point $x$ we have $S_a(x)=(a+1)x^a$ and $x^a((a+1)-ax)=1$. These give distinct values at distinct critical points. Hence $F$ is indecomposable. In any composition with both degrees at least two, a critical point of the outer polynomial either has multiple distinct preimages giving equal critical values or has a ramified preimage giving a nonsimple critical point.

Form the subfield of $\mathbb R(t)$ generated by all proper descendants of $Z$, including $V$. It contains $F(t^d)$ by the source row. By the [polynomial form of Lüroth's theorem, Theorem 5](https://arxiv.org/pdf/0803.3976#page=3) it equals $\mathbb R(h(t))$ for a real polynomial $h$. All descendant polynomials are polynomials in $h$, since any finite pole of a reduced rational function of $h$ would give a finite pole after substitution over $\mathbb C$.

Write $m=\deg h$. It is even. In fact all proper descendants have no real zeros and have even degree. For large $t>0$ choose $u\to+\infty$ with $V(t)=V(-u)$, possible by continuity. Backward uniqueness in the graph after dropping $Z$ gives equal values of every proper descendant at $t$ and $-u$. Expressing $h$ rationally in them shows $h(t)=h(-u)$ away from finitely many poles. This excludes odd degree.

Write $F(t^d)=g(h(t))$, normalizing $h$ to be monic with $h(0)=0$. All its nonzero exponents are congruent to $m\bmod d$. Indeed take the formal $(\deg g)$-th root of $F(t^d)$ divided by its leading coefficient inside the root, with leading term $t^m$. Its expansion has exponents $m-jd$, $j\ge0$, and agrees with $h$ in all positive powers by expanding $g(h)$ at infinity.

If $d\mid m$, then $h$ is a polynomial in $t^d$ of degree $m/d\ge2$ in that variable, since $d$ is odd. Indecomposability forces $g$ linear. Otherwise set $e=d/\gcd(d,m)>1$. Substituting a primitive $d$th root times $t$ shows $g$ is a polynomial in $X^e$. Thus $F(t^d)-F(0)$ is divisible by $h(t)^e$. A nonzero root of $h$ would give a root of multiplicity at least $e\ge3$ away from zero, impossible by simplicity of the critical points of $F$. So $h=t^m$, also impossible since the order of vanishing of $F(t^d)-F(0)$ is the odd number $d$, which must then be divisible by the even number $m$.

Thus every proper descendant is a polynomial in $F(t^d)$. Their product, with the source-row multiplicities and a constant, equals $F(t^d)$. Comparing degrees leaves exactly one direct recipient with multiplicity one. If it is ordinary, reparametrize by this recipient, a positive scalar multiple of $F(t^d)$. The remaining identities are polynomial identities in that parameter, the new source is linear and $S'_{a_i}(0)=1$. The graph after deletion again has a unique source, with positive leading coefficients in the new parameter. Induction proves the lemma. $\square$

## 4. The centered quadratic

In (4) a critical point at $-C$ requires $C^a((a+1)+aC)=1$. For $C\le1/2$ this is possible only when $a=2$ and $C=1/2$, by monotonicity in $C$ and $(1+3a/2)2^{-a}<1$ for even $a\ge4$. Here
$$
                S_2(Z_1(t))=(t^{2d}+3)/4 .
$$
Match $V(t)=V(-u)$ as in Lemma 2. Equality of the proper descendants gives equality of the displayed outputs, hence $u=t$. All proper descendants are even. With $w=t^2/3^{1/d}$ the output is $3(w^d+1)/4$, and the remaining identities are polynomial in $w$.

Suppose this output has at least two direct recipients. They have multiplicity one, since $w^d+1$ is squarefree. Just one, denoted by $\alpha(w)$, has the real zero $-1$. Its degree $m$ is odd and $0<m<d$. It cannot be $V$ since another direct recipient must reach $V$ and no right side of a remaining row can have a real zero. Nor does $\alpha$ occur on any remaining right side. Every remaining variable other than $\alpha$ has no real zero, either by its occurrence in such a row or by the factorization of $w^d+1$.

Match the values of $V$ at $w$ and $-u$ for large positive $w,u$, and use backward uniqueness after dropping the $\alpha$ row. Then, for the even exponent $a'$ at $\alpha$,
$$
 S_{a'}(\alpha(w))=S_{a'}(\alpha(-u)),\qquad
               \beta(w)=\beta(-u),\qquad \beta(w)=(w^d+1)/\alpha(w).
$$
For $X\to+\infty$, $Y\to-\infty$ with $S_{a'}(X)=S_{a'}(Y)$ one has $X+Y=-2/a'+o(1)$, by centering at $-1/a'$ and comparing the two leading terms. Consequently
$$
              w^d-u^d+2=(-2/a'+o(1))\beta(w).
$$
This implies $u>w$ and $u-w=O(w^{1-m})$. Hence $\alpha(w)+\alpha(-w)$ is bounded and is a constant polynomial. The roots of $\alpha$ lie on the unit circle and include $-1$, with the remaining roots paired by conjugation. Thus $w^m\alpha(1/w)=\alpha(w)$. The absence of positive even powers eliminates all interior coefficients by reciprocity, so $\alpha(w)=D(w^m+1)$ with $D>0$. But
$$
        \beta(-u)=\frac{u^d-1}{D(u^m-1)}
                     >\frac{u^d+1}{D(u^m+1)}=\beta(u)>\beta(w)
$$
for large $u>w$, since $\beta$ is eventually strictly increasing. This contradiction gives a single recipient. If ordinary it has the form $D'(w^d+1)$ with $D'>0$, so the derivative condition of Lemma 2 holds at the new source. This proves (3) also in the exceptional case.

## 5. Returning to the integer equations

All discarded rows have total output of log size $o(H)$ and cannot contribute to $P$. Therefore (3) gives (2) along every countersequence, proving the uniform assertion. At discarded rows the only possible prime outside their own set is $p$. Applying [Jets, Lemma 4](Jets.md) to this set bounds their total weight by $O_b(1+\log p)$, including when none of them supplies $p$.

Whenever a row on (3) points to a prime, its output cannot have two factors each of log size comparable to $H$. Only one factor could contain the single copy of that prime and everything left over has log size $o(H)$. For a fixed-exponent row, a composite length would give just such a factorization by splitting off one of the at least two cyclotomic factors. In the growing row, any fixed prime $d\mid n$ recurring on a subsequence would give two such factors
$$
           S_{n-1}(p)= S_{n/d-1}(p)\frac{p^n-1}{p^{n/d}-1}.
$$
This proves the assertions on lengths, also for the terminal row when $P$ is prime.

Suppose now that there are no discarded labels. There is at least one $z_i$ since the column at $p$ has a predecessor. The exact equations become
$$
 z_1=S_{n-1}(p),\qquad
           S_{a_i}(z_i)=p^{m_i}z_{i+1}\quad(1\le i\le k),
               \qquad z_{k+1}=P .
$$
Take the first $i$ with $m_i>0$, fixing it on a subsequence. Since $z_1\equiv1\bmod p$, iterating $u_1=1$, $u_{j+1}=S_{a_j}(u_j)$ up to this index shows $p\mid u_{i+1}$. This fixed positive integer bounds $p$.

Fix $p$ on a further subsequence. In $\mathbb Q_p$, $z_1$ tends to $\gamma_1=1/(1-p)$. If $z_i\to\gamma_i\in\mathbb Q$, then $S_{a_i}(\gamma_i)$ is nonzero by real positivity. Thus $m_i$ stabilizes to its valuation at $p$ and $z_{i+1}\to S_{a_i}(\gamma_i)/p^{m_i}$, again rational. This completes the proof. $\square$

## 6. Why the discarded primes matter

The following family satisfies the local hypotheses with no bound on $H$. Take the labels 3 and 13 with exponents $2,n-1$, where $n$ is any odd multiple of 3 not divisible by 9. Then
$$
        S_2(3)=13,\qquad S_{n-1}(13)=3P,\qquad
                         P=S_{n-1}(13)/3.
$$
Lifting the exponent gives $v_3(S_{n-1}(13))=v_3(n)=1$. The exterior integer is coprime to both labels. Each column receives one copy and 3 is discarded in the limit. One cannot upgrade (2) to bounded total weight under just the local assumptions.

More generally let $q$ and $p=q^2+q+1$ both be odd primes. With exponents $2,q-1$ at $q,p$ one has $S_2(q)=p$ and $S_{q-1}(p)=qP$ with $P$ coprime to $pq$ by the same calculation. Examples include $q=3,5,17,41$. We make no assertion that there are infinitely many such pairs. Neither example constructs an odd perfect number. The unfilled copies still have to arrive from outside the group.

The [checks](source/RankOne-source/verify.py) test the examples and finite polynomial identities. No computation here verifies (F) or the asymptotic conclusion. This proof draft has not been peer reviewed or formally verified.
