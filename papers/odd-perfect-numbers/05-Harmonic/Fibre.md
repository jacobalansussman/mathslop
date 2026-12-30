# Divisor sums in the shtuka model and a bound on equivariant rank

**Jacob Sussman** · AI-assisted proof draft for review

Let $N>1$ be an odd perfect number. Write $a_p=v_p(N)$, $S_a(x)=\sum_{j=0}^a x^j$, $S_p=S_{a_p}(p)$ and $k=\omega(N)$. Put
$$
 T=\sigma(N)=2N,\quad M=\operatorname{lcm}_{p\mid N}S_p,\quad
 D=\log(T/M),\quad L=\log N.
$$
For each prime $q\mid T$ let $m_{pq}=v_q(S_p)$, $A_q=\sum_p m_{pq}$, $b_q=\max_p m_{pq}$, $d_q=A_q-b_q$. Thus $D=\sum_q d_q\log q$ measures exactly what is lost by retaining one largest contribution per receiving prime.

The Galois sets $X=\prod_p\mu_{S_p}$ and $Y=\mu_T$ have equal cardinality, where $\mu_m$ denotes the $m$th roots of unity. We compute the maximum possible rank of an equivariant linear map on their permutation modules. We also give a conditional lower bound for $D$ via a two-prime estimate. The calculations show why one cannot infer a large equivariant map from equality of the cardinalities. Perfection itself does not require such a map.

## 1. The released definitions

All source links to [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) refer to revision 9924a35. We have not independently built or checked that development. The only conjectural input to our arithmetic estimates is specified in Section 4.

Let $\chi_2$ be the 2-adic cyclotomic character. For each fixed $a$, the continuous semisimple representation $\bigoplus_{j=0}^a\chi_2^j$ is unramified away from 2. Its trace at arithmetic Frobenius at $p\ne2$ is $S_a(p)\le(a+1)p^a$ by [the Frobenius convention](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L15299-L15307). This meets the input conditions of [RepresentationHasShtuka](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28639-L28689) with exponent $a$. Assuming that assertion, its short-vector conclusion applies with its filters, lifts and good-prime restrictions, in particular $p>3$. The powers of Frobenius in its transport clause act by conjugation, which is trivial on this diagonal algebra.

For a construction over all prime factors at once, let $\Gamma=(\mathbb Z/T)^\times$, and let $\Pi$ be the permutation action of $\Gamma$ on the disjoint union $X\sqcup Y$. Write $\bar g$ for the cyclotomic image of $g$ in $\Gamma$. The following data realize [Positive.Motive](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28592-L28626) for each fixed $N$ at the level of ordinary mathematics.

* Use the full absolute Galois group of $\mathbb Q$ and $O=\mathbb Z_2[\Gamma]$ acting through $\Pi$. The primitive roots in $Y$ form a regular orbit, so this algebra acts faithfully. Use matrix trace, transpose as involution and $\rho(g)=\chi_2(g)\Pi(\bar g)$.
* In [GalRep](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28240-L28265) take the excluded set to contain 0, 2, 3 and the primes dividing $T$. Continuity and unramifiedness follow from the cyclotomic actions. The trace pairing is nondegenerate. Indeed the Gram matrix of $\operatorname{tr}(x^t y)$ on the group basis has rational entries and is positive definite over the reals by faithfulness. Its determinant stays nonzero over $\mathbb Q_2$.
* For [Small](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28292-L28300), $O$ is free of rank $\varphi(T)$. Lifts of all elements of $\Gamma$ give a frame at depth zero since the scalar twists are units. The index is one and the excluded set is fixed for a constant family. The Frobenius trace at a good prime $r$ is $r$ times the number of fixed points of $\Pi(r)$, bounded by $2Tr$. This meets the polynomial bound with denominator one for sufficiently large $r$.
* Transpose preserves trace and reverses products. We have $\rho(g)\rho(g)^t=\chi_2(g)^2 I$, giving $r^2 I$ at Frobenius at $r$.

This verifies the object’s defining properties on paper. It does not supply a sequence satisfying the separate fixed-vector conditions in the positivity statement. Moreover $\varphi(T)$ grows with $T$, whereas [LangTheoremOverIntegers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28702-L28710) requires one fixed algebra across its index. The distinction matters even before imposing the conditions on its quotient.

## 2. Exact equivariant rank

**Theorem 1.** The largest equivariantly bijective invariant subsets of $X$ and $Y$ have size $M$. The maximum rank $R$ of a Galois-equivariant map $\mathbb Q_2[X]\to\mathbb Q_2[Y]$, also after the common twist by $\chi_2$, satisfies
$$
 R=\prod_{q\mid T} q^{b_q}\big(1+d_q(1-1/q)\big),\qquad
 \frac RT\le\exp\left(-\left(1-\frac{\log 2}{\log 3}\right)D\right).
$$
The formula only needs $T=\prod S_p$. For the bound we use $v_2(T)=1$.

**Proof.** Cancel the common twist. By cyclotomic surjectivity we can work with $\Gamma$. Its subgroup $K$ of units congruent to 1 modulo $M$ acts trivially on $X$. In $Y$ the fixed points are $\mu_M$. Indeed in the $q$-part any order $q^j$ above $q^{b_q}$ is moved by the unit $1+q^{b_q}$ on that part. Conversely one can embed $\mu_M$ by assigning each of its primary parts to a row attaining the maximum. This proves the set assertion.

A linear map lands in the $K$-invariants of the target. They have basis the orbit sums. Work at one prime, writing $A=A_q$, $b=b_q$, $d=A-b$. Orders through $q^b$ give $q^b$ singleton orbits. At order $q^j$ with $j>b$, reduction of the primitive exponents modulo $q^b$ gives exactly $\varphi(q^b)$ orbits, permuted as the primitive $q^b$th roots. Thus the dimension locally is $q^b+d\varphi(q^b)$.

To attain this bound choose a factor of order $q^b$ on the source side. The remaining factors have product of sizes $q^d$. With these remaining coordinates trivial, the chosen factor supplies every level through $b$. With its first coordinate primitive, there are $q^d$ orbits in total of the type at level $b$, since each stabilizer is the kernel of reduction modulo $q^b$. As $q^d\ge d+1$, there are enough copies. Taking products over primes gives a subset of the source isomorphic to the orbit set. Map its basis to the orbit sums and the remaining basis vectors to zero. Finally $1+d(1-1/q)\le 2^d$, and $d_2=0$, giving the exponential bound. $\square$

For instance $N=945$ is an odd **imperfect** control. Its sums are $40,6,8$, so $T=\sigma(N)=1920$, $M=120$. The formula gives $R=360$. This illustrates the rank calculation on equal-sized sets when 2 splits. The displayed exponential estimate was stated for the one-copy case. [A finite check](source/Fibre-source/verify.mjs) enumerates the kernel orbits and matches stabilizers for all 499 odd inputs from 3 through 999, always using the actual divisor sum. It tests the group calculation only.

## 3. Which flags retain the loss?

The [chart and Gaussian definitions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L27835-L27904) provide a useful check. Split a set of size $T$ into a product of digit sets of size $q$, one for each copy counted by $m_{pq}$. Use equality of each digit for the chart. Grouping by row and grouping by receiving prime are both coarsenings of this chart. This statement concerns the underlying finite set and does not make digit splitting an equivariant group isomorphism.

Give coefficient one to all copies outside a maximizing row for each $q$ and zero to the others. In any system satisfying the chart axioms the resulting flag has squared norm exactly $D$. Each digit has entropy $\log q$, the chart law is the sum of the selected independent centered Gaussians and the [squared norm](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L11934-L11954) is its second moment.

There is a limit to what one can infer from this calculation. For simple coefficients $c_v$ on this one chart and an admissible place weight $w$, the [Harder–Narasimhan chart rule](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28017-L28029) gives the horizontal flag with coefficient vector $\int w(v)c_v\,dv$. Indeed the positive scale cancels and the common translation disappears by Haar invariance of the [place measure](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L27618-L27655). Hence the two flags in [Scaling.TheoremC](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28555-L28580) agree before reduction whenever its hypotheses hold. Scaling on this chart alone gives no lower bound for $D$.

## 4. A two-prime estimate, including exceptional curves

For the rest of the note assume the following rational truncated height inequality. For a fixed smooth projective variety, a reduced simple normal crossings divisor $\Delta$, an ample divisor $A$ and $\epsilon>0$, outside a proper closed subset,
$$
           h_{K+\Delta}\le N^{(1)}(\Delta)+\epsilon h_A+O(1).
 \tag{V}
$$
The count charges a prime once on meeting the boundary, including at a crossing. Only curves and a product of two projective lines are needed. This is the hypothesis used in [Wedges](Wedges.md). It also follows from the rational case of the release’s [Pair.IsLogForm and VojtaWeak](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/Statement.lean#L21-L77) on these models.

Here is the translation. Choose a very ample embedding with a first coordinate normalized to 1 in the function field and take homogeneous equations cutting out the boundary together. Take $m=1$ and $k$ sufficiently large that $K+\Delta+kA$ is globally generated, with $A$ the embedding divisor. Use the coefficients of a generating set of sections in the basis of top forms dual to the chosen derivation basis, trivializing the twist by the first coordinate. On any projective chart division by the corresponding coordinate to power $k$ gives regular linear combinations of logarithmic Jacobians. Locally the boundary parameters supply logarithmic differentials, and ordinary parameters can be translated to units and their differentials written as regular multiples of logarithmic ones. On the product used here one can take the rational polynomial defining each root divisor as a local parameter because the roots are simple. On a smooth curve use a uniformizer at each closed boundary point. This verifies the local form condition. The projective height of the sections is $h_{K+\Delta}+k h_A+O(1)$ by generation, and the truncated count agrees outside finitely many primes by reduction of the defining equations. Cancel $k h_A$ and discard the closed subset where the required finite data cannot be evaluated. We use (V) explicitly as an assumption regardless of the status of that formal development.

**Lemma 2.** Fix even $a,b\ge2$. Suppose positive integers $x,y\to\infty$ satisfy $y\mid S_a(x)$ and
$$
 \log\operatorname{rad}S_a(x)\le(a-1+o(1))\log x,\qquad
 \log\operatorname{rad}S_b(y)\le(b-1+o(1))\log y .
$$
Then $\log y=o(\log x)$.

**Proof.** Otherwise pass to a sequence with $\log y\asymp\log x$. The upper bound follows from divisibility. Mark on the first projective line infinity and the roots of $S_a$, on the second zero, infinity and the roots of $S_b$. These are distinct on each line. Apply (V) on their product. The log canonical divisor has bidegree $(a-1,b)$. At integral points the count is at most
$$
 \log\operatorname{rad}(S_a(x)S_b(y))+O(1)
$$
because every prime dividing $y$ already divides $S_a(x)$. For sufficiently small fixed $\epsilon$ there is a contradiction off the exceptional locus, with a margin comparable to $\log y$. Thus infinitely many points lie on one fixed irreducible curve. Both coordinates are nonconstant. We can take the curve geometrically integral over $\mathbb Q$ since distinct conjugate components have finite intersection.

On its smooth projective normalization $C$ let $z=S_a(x)/y$. All three functions are integral at the selected points in the sense that their values are rational integers. After removing finitely many points we have rational lifts. Mark the reduced divisor $\Delta$ consisting of all poles of $x,y,z$ and all zeros of $S_b(y)$. Outside finitely many bad primes the selected points avoid the pole divisors on reduction because the three functions extend as maps to projective lines. Thus the count is at most $\log\operatorname{rad}S_b(y)+O(1)$. Writing $d=\deg(y:C\to\mathbb P^1)$ we get
$$
                       \deg(K_C+\Delta)\le (b-1)d .
$$
Indeed on a curve the height ratio to $h(y)$ tends to the degree ratio for points of unbounded height. This follows by subtracting a rational multiple of the pole divisor and bounding on both sides using divisors of positive degree. Apply (V) for successively smaller fixed $\epsilon$.

Let $B$ consist of infinity and the roots of $S_b$ on the target line. Riemann–Hurwitz gives, up to linear equivalence,
$$
 K_C+\Delta=y^*(K_{\mathbb P^1}+B)
               +R_{\rm out}+\Delta_{\rm extra},
$$
where $R_{\rm out}$ counts ramification outside $y^{-1}B$ and $\Delta_{\rm extra}$ counts marked points outside it. Both effective terms must vanish by the degree inequality.

Compactness gives a real pole of $y$. On its real circle take an open interval between successive poles, allowing the same pole at both ends. The polynomial $S_b$ has no real roots because $b$ is even. Thus there is no ramification on the interval and $y$ is strictly monotone. Its two infinite limits must have opposite signs. At a zero of $y$ on the interval, $x,z$ are finite by absence of extra marked points. But $S_a(x)=yz=0$ is impossible over the reals. This excludes the exceptional curve. $\square$

In particular a square row whose output is a square times a factor of logarithm $o(\log p)$ meets the first bound with $a=2$, since $\operatorname{rad}(c u^2)\le cu$. Two such rows joined by divisibility must be far apart on the logarithmic scale.

## 5. The missing rank in an unbounded family

**Theorem 3.** Assume (V). Along any sequence of odd perfect numbers tending to infinity,
$$
                \boxed{\displaystyle \frac{D\log k}{L}\longrightarrow\infty.}
$$
More precisely, along any such sequence on which $D=o(L)$,
$$
       \frac1L\sum_{q\mid T}d_q\log q\,\log r_q\longrightarrow\infty,
       \qquad r_q=\#\{p:m_{pq}>0\}.
 \tag{1}
$$
Consequently $D\gg_C L$ for large members of any family with $\sum_q A_q\log q\,\log r_q\le CL$. This includes bounded exponents. By Theorem 1 the maximum relative linear rank then tends to zero at least as fast as a fixed negative power of $N$.

**Proof.** We first record that for every fixed $j$ there is $\eta_j>0$ such that any $j$ or fewer prime powers omit at least $\eta_j L$ of the weight $W_p=a_p\log p$ for large $N$. Otherwise along a subsequence we have a product $m$ of at most $j$ full components of positive limiting relative weights, with $w=N/m$ and $\log w=o(L)$. Pass to limits for each $\log p/L$. The ratio $\sigma(m)/m=2w/\sigma(w)$ has denominator at most $\sigma(w)\le w^2$. It differs by $O(e^{-\delta L})$ for some fixed $\delta>0$ from
$$
                      \prod_{p\mid m,\ \log p=o(L)}\frac{p}{p-1}.
$$
For the indicated bases use $p^{-(a_p+1)}\le e^{-\delta L}$, and the other bases have $1/p$ exponentially small. The product has denominator $e^{o(L)}$, forcing equality. A nonempty product has negative 2-adic valuation and an empty one equals one, both impossible. In particular $k\to\infty$.

Now assume $D=o(L)$. In each column choose a row giving the maximum. Set aside the unique odd-exponent prime $E$ and the maximizing row of column $E$, calling this set $J$. In each remaining row write $S_p=c_p u_p^2$ with $c_p$ squarefree. Then
$$
                  \sum_{p\notin J}\log c_p\le 2D .
$$
Indeed each column other than $E$ and 2 has even total. Every odd entry away from its chosen maximum costs at least one lost copy, and an odd maximum needs at least one odd entry elsewhere. Column $E$ has its maximum set aside. The factor 2 occurs only in row $E$.

The one-dimensional case of (V) with boundary $0,1,\infty$ gives integer $abc$. From $p^{a_p+1}=1+(p-1)S_p$ and $\operatorname{rad}S_p\le\sqrt{S_pc_p}$ one obtains
$$
 (a_p+1)\log p\le(1+\epsilon)
 \left(2\log p+\tfrac12\log S_p+\tfrac12\log c_p\right)+O_\epsilon(1).
$$
At $\epsilon=1/20$, for $a_p\ge4$ the coefficient left after moving the base terms across is at least $a_p/6$. Since $k=o(L)$ by distinctness of primes and $\sum_p\log(S_p/p^{a_p})=\log 2$, the total weight of rows outside $J$ with $a_p\ge4$ is $o(L)$.

Consequently, outside $J$ and a set of weight $o(L)$ the rows are squares with $p\to\infty$ and $\log c_p=o(\log p)$ uniformly. Indeed discard labels below a slowly increasing cutoff and use the sum bound on $\log c_p$ with a slowly decreasing relative threshold. Call the remaining rows good.

Consider the probability distribution on arrows with mass $m_{pq}\log q/\log T$ and denote its random source and target by $P,Q$. A positive fraction of its mass joins two good vertices. To see this, remove from the sources $J$ and the maximizing parents of the columns in $J$, at most four vertices in total. The first paragraph leaves positive mass. Other bad sources cost $o(1)$ since the source weights are $\log S_p=W_p+\log(S_p/p^{a_p})$. Edges into $J$ still present cost at most $D/\log T$, and remaining bad target weights, including 2, total $o(1)$.

By Lemma 2 every good-to-good arrow has $\log q/\log p=o(1)$ uniformly, since any sequence violating this would contradict the lemma. As $m_{pq}\le2$ for good targets, its conditional probability given $p$ is at most $2\log q/\log S_p=o(1)$. The conditional entropy $\mathcal H(Q\mid P)$ tends to infinity by summing the negative logarithms of these probabilities against their positive total mass.

The two marginal probability vectors have total variation $\log 2/\log T$ after adding a zero source coordinate at 2. Their entropy difference is $o(1)$ by the elementary bound $h_2(t)+t\log(k+1)$ at total variation $t$, where $h_2$ is binary entropy in nats. This bound follows by coupling with mismatch probability $t$, then revealing the mismatch indicator. Hence $\mathcal H(P\mid Q)\to\infty$ too. At target $q$ the indicator of missing the chosen maximum has probability $d_q/A_q$. Revealing that indicator first gives
$$
 \mathcal H(P\mid Q)\le\log 2+\frac1{\log T}
                \sum_q d_q\log q\,\log r_q .
$$
This proves (1). As $r_q\le k$, a subsequence with $D\log k/L$ bounded would have $D=o(L)$ and contradict (1). The stated moment bound likewise rules out any subsequence with $D/L\to0$. $\square$

The estimate permits $D=o(L)$ when incoming multiplicities are unrestricted. It supplies no lower bound on the rank of an intertwiner that perfection would force. Both limitations matter for the nonexistence problem.
