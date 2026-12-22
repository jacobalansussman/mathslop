# Linked primes, logarithmic size and the smallest regular component

21 December 2026 · LP2 · Research draft for independent review

## What is established in this draft

1. **Conditional on an external height inequality.** A pair of linked primes cannot both have a very small squarefree part in their quadratic divisor sums if the second prime carries a fixed fraction of the first prime's logarithmic size. Section 2 deals with the exceptional curves rather than discarding them. Applied to the [SF5 forest](Shared-supply-2026-12-21-SF5.md), this proves a positive logarithmic share for bounded branching among components of exponent two. More generally it works if a fixed number of children per parent collectively retain a fixed fraction of total height. With unrestricted branching it gives a sublogarithmic loss in the number of vertices.
2. **Elementary implication.** A lower bound for the odd part of a reduced numerator, only when it is a square, would exclude every odd perfect number. It is an open conjecture, distinct from the logarithmic bound.
3. **Exact counterexample and finite checks.** Removing the square hypothesis gives a false statement, even with three components and external numerator coprime to the number. The square version passed for the tested regular parts with all possible Euler components covered by an elementary reduction.
4. **Gaps.** No proof for simultaneous splitting over arbitrarily many small children, and no proof of the square-numerator conjecture. The two steps in the previous status report describe a research direction. There is no established implication from the first one alone to nonexistence. No novelty or Lean claim.

## 1. Height input and notation

Put $F(X)=X^2+X+1$. Write $\mathrm{sf}(u)$ for the product of primes having odd valuation in $u$, distinct from the radical $\mathrm{rad}(u)$ of all primes dividing it. Define $c(t)=\log\mathrm{sf}(F(t))$. The elementary inequality
$$
\mathrm{rad}(u)^2\le u\,\mathrm{sf}(u)
$$
follows one prime at a time.

**External assumption V.** Use [Theorem A, pp. 1–2, OpenAI, Vojta's conjecture and strong Bombieri–Lang, December 11 preprint](https://mathcommunity.github.io/oai-math-revised/papers/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) in the following form. For a fixed smooth projective variety over the rationals, a reduced normal-crossings boundary $D$ and an ample height $h_A$, outside a proper closed set and for rational points,
$$
h_{K+D}\le N^{(1)}(D)+\epsilon h_A+O_\epsilon(1).
$$
Here $N^{(1)}$ counts each finite prime of contact once across the whole boundary. A fixed number of bad primes can always be absorbed. We need the surface $(\mathbb P^1)^2$, its exceptional curves after normalization, and the three-marked line. I checked the stated scope and the once-per-prime convention, not the proof, formal correspondence or acceptance of this external input. All results invoking V below are conditional. Standard facts used on curves are [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B), functoriality of Weil heights, and that a divisor of positive degree on a smooth projective curve is ample. The last fact suffices for all asymptotic height comparisons below.

## 2. A linked-pair estimate including the exceptions

**Claim under V.** For every $\eta>0$ there is a finite $K_\eta$ such that for primes $x,y$ with $y\mid F(x)$,
$$
\boxed{\log y\ \le\ \eta\log x + K_\eta(1+c(x)+c(y)).} \tag{1}
$$
No bounded branching, bound on exponents elsewhere or assumption of perfection enters this statement.

**Surface step.** Mark $0,\infty$ and the two roots of $F$ on each factor, using the union of the eight vertical and horizontal geometric divisors. This reduced divisor is defined over the rationals, has geometric normal crossings and gives log canonical bidegree $(2,2)$. Set $u=\log x$, $v=\log y$. For integral coordinates the truncated count is at most
$$
\log\mathrm{rad}(xyF(x)F(y))+O(1)
\le 2u+v+\tfrac12(c(x)+c(y))+O(1).
$$
The prime $y$ is already in $F(x)$. The last step uses the elementary radical inequality and $F(t)\le 2t^2$ for $t\ge2$. Thus V off its exceptional locus gives
$$
(1-\epsilon)v\le\epsilon u+\tfrac12(c(x)+c(y))+O_\epsilon(1).
$$
Choose a positive rational $\epsilon$ with $\epsilon/(1-\epsilon)\le\eta$. This leaves finitely many curves and isolated points, a genuine issue for this deduction.

**Curve step.** It is enough to handle one fixed geometrically irreducible curve carrying infinitely many such rational points. Components not defined over the rationals have rational points in their intersections with distinct conjugates, a finite set. Discard finitely many singular points and pass to the smooth projective normalization $C$. Denote the coordinate maps by $X,Y$. If $Y$ is constant, bounded $v$ suffices. Otherwise put $d=\deg Y$. We only need curves with a real point of finite $Y$.

Let $B$ be the three values $\infty$ and the two nonreal roots of $F$, and $D_0=(Y^{-1} B)_{\rm red}$. Riemann–Hurwitz gives
$$
\deg(K_C+D_0)=d+\sum_{Y(P)\notin B}(e_P(Y)-1).
$$
If the sum is positive, set $D'=D_0$. Otherwise $Y$ is unramified over every finite real value. The image of $C(\mathbb R)$ in the finite real line is closed there by compactness, and open there by the real inverse function theorem. It is nonempty, hence contains zero. Pick a real point $P$ over zero. This point is algebraic because $Y$ is finite. The value $X(P)$ is real or infinity, so is not a root of $F$. This exclusion holds throughout its Galois orbit $E$. Put $D'=D_0+E$ with $E$ reduced. In either case
$$
\deg(K_C+D')\ge d+1.
$$

**Why the extra mark costs nothing.** Outside finitely many primes the maps, the marked points and their disjointness from the indicated closed sets have good reduction. A rational point with integer coordinates $x,y$ meeting $E$ modulo a prime $r$ would have $r\mid y$, hence $r=y$ by primality. The link implies $F(x)=0\bmod r$. This contradicts disjointness of $E$ from the inverse image under $X$ of the roots of $F$, also when $X(P)=\infty$. Contact with a pole of $Y$ is excluded by integrality. Consequently
$$
N^{(1)}(D')\le\log\mathrm{rad}(F(y))+O_C(1)\le v+\tfrac12 c(y)+O_C(1).
$$
The prime assumption on $y$ matters. A composite $y$ with only some factors dividing $F(x)$ does not justify this step.

For $A=Y^*\mathcal O(1)$ we have $h_A=v+O_C(1)$ and degree $d$. The divisor $2d(K_C+D')-(2d+1)A$ has positive degree, so its height is bounded below. Applying V to this fixed curve with tolerance $1/(4d)$ and absorbing finitely many exceptional points yields
$$
(1+1/(2d))v\le v+\tfrac12c(y)+v/(4d)+O_C(1),
\qquad v\le 2d\,c(y)+O_C(1).
$$
Take the maximum over the finite exceptional list. This proves (1). The constant can depend on $\eta$ through that list. No claim of a useful numerical size follows.

## 3. Applying the pair bound across arbitrary exponent layers

Assume a hypothetical odd perfect $N=\prod_{x\in S}m_x$, $m_x=x^{a_x}$, $n=|S|$. Let $q$ be its Euler prime, $H$ the primes with multiple distinct suppliers, and
$$
h_x=\log m_x,\qquad L=\log N,\qquad B=\log 2+\sum_{r\in H}h_r .
$$
Use the [SF5 forest and its proof](Shared-supply-2026-12-21-SF5.md), including the published [square case of Theorem NL](https://journals.msp.org/mscand/article/download/659/658). A child $y$ of $x$ receives all copies of $y$ from $\sigma(m_x)$ and has no other supplier. With children $Y_x$, define
$$
C_x=\frac{\sigma(m_x)}{\prod_{y\in Y_x}m_y},\quad b_x=\log C_x,\quad
z_x=\sum_{w\text{ in subtree of }x} b_w.
$$
The integer $C_x$ records every exact payment to $H$ plus the one factor 2 at $q$. In particular
$$
\sum_x b_x=B,\qquad h_x<z_x\le h_x+\log2<2h_x,\qquad z_x=b_x+\sum_{y\in Y_x}z_y.
$$
All but at most two $C_x$ are at least 2, so $n\le 2+B/\log 2=O(B)$. Every single component has $h_x\le B$. Set aside $q$ and its possible unique parent, costing at most $2B$. At every other source $x$ all child exponents are even. Hence
$$
\log\mathrm{rad}(\sigma(m_x))\le\tfrac12(h_x+\log2+b_x).
$$
In particular, if $a_x=2$ then $c(x)\le b_x$.

**Larger exponents.** On the three-marked line V implies $(19/20)\log c\le\log\mathrm{rad}(abc)+O(1)$ for positive coprime $a+b=c$. Apply this to $1+(x-1)\sigma(m_x)=x^{a_x+1}$. Using the previous bound gives
$$
(9/20-21/(20a_x))h_x\le b_x/2+O(1).
$$
For $a_x\ge4$ the coefficient is at least $3/16$. Thus all vertices other than exact squares, together with the set-aside vertices, have total height $O(B)$. Call these vertices exceptional for this paragraph only. Their immediate children also have total height $O(B)$, since each child list sums in height to at most $h_x+\log2$.

**The remaining edges.** Here an exact square means $a_x=2$. Call a vertex ordinary if $a_x=2$ and it was not set aside. For an ordinary-to-ordinary forest edge $x\to y$, (1) yields
$$
h_y\le\eta h_x+2K_\eta(1+b_x+b_y). \tag{2}
$$
Every $y$ is a child only once. If we select any at most $k$ ordinary children per ordinary parent, their combined height $M_k$ satisfies
$$
M_k\le k\eta L + O_{k,\eta}(B). \tag{3}
$$
In particular $M_k$ can refer to the $k$ largest children at each such parent. Counting $b_x$ for every child without the factor $k$ would be an error. This is the unbounded branching gap.

**Bounded branching theorem under V.** If there are at most $k$ ordinary children per ordinary parent for fixed $k$, all vertices except the selected children have total height $O(B)$, including the roots themselves. Taking $\eta=1/(2k)$ gives $L=O_k(B)$ for $k\ge1$. The case $k=0$ is immediate. The additive $\log2$ in $B$ is absorbed since $H$ is nonempty and the component sizes exceed 2. Thus for some $c_k>0$,
$$
\sum_{r\in H}a_r\log r\ge c_k\log N.
$$
More generally the conclusion holds with constants depending on $k,\rho$ if $M_k\ge\rho L$ for some fixed $\rho>0$. Conversely along any putative sequence with $B/L\to0$, every fixed $k$ captures only $o(L)$, by (3) for arbitrary $\eta$. The conclusion concerns total height, not the number of vertices.

## 4. An unrestricted estimate and a test that defeats a shortcut

Under V, for every $\delta>0$ we obtain the uniform bound
$$
\boxed{L\le B\big(K'_\delta+\delta\log n\big).} \tag{4}
$$
To prove it, fix $0<\lambda<1$. Edges with $z_y>\lambda z_x$ have fewer than $1/\lambda$ children per parent. Their total child height is $O_\lambda(B)$ by the following detail. For ordinary pairs $h_y>\lambda h_x/2$, so take $\eta=\lambda/4$ in (2) and absorb $\eta h_x$ into $h_y/2$. The other cases have already been paid for in Section 3.

For edges with $z_y\le\lambda z_x$, sum $z_y$ by expanding it into descendant $b_w$. A positive $b_w$ occurs at most $\log(B/b_w)/\log(1/\lambda)$ times since the subtree weights decrease and each selected edge contracts by at least this factor. Zero terms contribute nothing. Thus the sum is at most
$$
\frac{\sum_{b_w>0} b_w\log(B/b_w)}{\log(1/\lambda)}
\le \frac{B\log n}{\log(1/\lambda)} .
$$
The last step is the elementary entropy bound for the probabilities $b_w/B$. Take $\lambda=\exp(-1/\delta)$. This proves (4), including the roots' cost in $K'_\delta$. In particular $L/B=o(\log n)$ as $n$ grows under V. One cannot send $\delta$ to zero at fixed $n$ while ignoring $K'_\delta$.

**Why this falls short.** A complete $d$-ary tree of depth $d$ with unit costs $b_w$ has $z_{\rm child}<z_{\rm parent}/d$ and $\sum z_w/z_{\rm root}\ge d$. Indeed the latter is one plus the average depth, and the average shortfall from depth $d$ is at most $1/(d-1)$. For every fixed $\eta$ this family respects the form of the pair bounds with a finite constant depending on $\eta$. For example take abstract heights $h_w=z_w-1/4$. At large $d$ the ratio is at most $2/d$, and the finitely many smaller trees can be absorbed. This is a counterexample to an inference using only the relaxed size estimates, not an arithmetic network. A genuine local split already occurs at $F(653)=7\cdot13^2\cdot19^2$.

A possible next target is a bound on the *sum* of the heights of linked primes $y$ with small $c(y)$ and $y^2\mid F(x)$, independent of their count. The curve argument does not permit replacing the prime $y$ by the product of all such primes. Also $F(\prod y_i)$ need not be related to $\prod F(y_i)$.

## 5. A separate route to an actual contradiction

Let $m=Q^\alpha t^2$ be odd and deficient, $Q$ prime, $Q\equiv\alpha\equiv1\bmod4$, $\gcd(t,Q)=1$, with at least two distinct primes in $t$. Put
$$
\frac{\sigma(m)}m=\frac{2A}D\quad\text{in lowest terms},\qquad
b=\min_{r\mid t,\ r\ {\rm prime}}r^{2v_r(t)} .
$$
The numerator has exactly one factor 2 by this Euler shape. Here $A$ is the odd part of the reduced numerator. The minimum only ranges over the regular components.

**Independent conjecture to test.** If $A$ is a square, then $A\ge b$.

**Implication, elementary.** For completeness, $N$ has at least four distinct primes. The upper bound $\prod_{p\mid N}p/(p-1)$ on abundancy leaves only $\{3,5,r\}$ with $r\in\{7,11,13\}$ among supports of at most three odd primes. Indeed $3\cdot5\cdot17<2\cdot2\cdot4\cdot16$ and $3\cdot7\cdot11<2\cdot2\cdot6\cdot10$. If 5 is special, none of 3, 7 or 13 can supply 5 since they have order four modulo 5 and regular lengths are odd. For 11 to supply 5 its length must be divisible by 5, forcing $1+11+11^2+11^3+11^4=16105=5\cdot3221$ into $2N$, where 3221 is coprime to $2\cdot3\cdot5\cdot11$. The only other possible Euler prime is 13. Then 5 has even exponent so its divisor sum cannot supply 3. For 13 to supply 3 its length must be divisible by 3, forcing $1+13+13^2=3\cdot61$ into $2N$, also impossible.

Delete the smallest regular component $p^a$ from $N$, leaving $m$. Then
$$
\frac{\sigma(m)}m=\frac{2p^a}{\sigma(p^a)}.
$$
The fraction is reduced because $\sigma(p^a)$ is odd and prime to $p$. It is below two. Thus $A=p^a$ is an odd square and is strictly smaller than every remaining regular component, a contradiction to the conjecture. In fact it is a prime power coprime to $m$, so these extra restrictions are available if the wider conjecture fails. No abc or V input enters this reduction.

**Counterexample to omitting the square condition.** Take
$$
m=13^4\cdot191^2\cdot30941=32238474974381.
$$
The Euler prime is $30941$. The exact facts
$$
\sigma(13^4)=30941,\qquad \sigma(191^2)=13^2\cdot7\cdot31,\qquad
\sigma(30941)=2\cdot3^4\cdot191
$$
give $A=17577=3^4\cdot7\cdot31$, $D=32279=13^2\cdot191$ and $b=28561$. Here $2A/D<2$, $\gcd(A,m)=1$, yet $A<b$. This also demonstrates how a cycle of real prime-power divisibilities can produce a small reduced numerator.

## 6. Reproducible finite test with no assigned cutoff on the Euler component

Write $s=t^2$, $S=\sigma(s)$, $w=Q^\alpha$. Since $S$ is odd, $A$ is the odd part of the numerator after reduction. For an offending $A<b$ we have $D<2A<2b$ since $\sigma(m)>m$. As $w\mid S D$ by comparison of $Q$-valuations, we must have $w<2b Q^{v_Q(S)}$.

If $Q\nmid S$, the reduced numerator $S/\gcd(S,s)$ divides $A$ by prime valuations. The checker verifies this base numerator is at least $b$ for every deficient $s$ in the tested range. If $Q\mid S$, the checker factors the local divisor sums to list every possible $Q$, tests $w=Q,Q^5,Q^9,\ldots$ up to the derived strict bound and stops early only at abundance, which persists for higher exponents. The divisor sums factored are below $(250002)^2$, and trial divisors through 250001 suffice. All arithmetic uses integers.

Run the [checker](verify_linked_deletions_20261221_LP2.py) with Python 3.9+ and assertions enabled. See the [exact output](linked_deletions_20261221_LP2.log). The finite range is odd $t\le250000$ with at least two distinct prime factors. Of 102825 regular parts, 100862 were deficient. There were 144985 candidate pairs $(t,Q)$ with $Q\mid S$, and 146107 deficient Euler components explicitly tested. Only the counterexample above had $A<b$. There was no such case with square $A$. The linked-prime sample, abstract trees and numerator scan do not verify V, the curve proof or the unrestricted conjecture.

## 7. Research log

The project inputs were SF5, JR40, the [cut identities](Euler-free-cut-duality-2026-12-21.md), the older odd-perfect abc and exceptional-set drafts, and the saved witness-selection work through draft 22. The new transfer is to keep the shared prime in a joint two-coordinate test and then repeat the height argument on the exceptional locus itself. Selecting the largest children before summing controls the cost of reusing a parent's information. Counting each local result as independent would discard the factor $k$ in (3). No complexity-class hypothesis is used.

Positive-moment estimates alone do not justify taking the logarithmic limit.
