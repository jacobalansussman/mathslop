# Logarithmic derivatives and the prime divisor graph with unrestricted exponents

**Jacob Sussman** · AI-assisted proof draft for review

The graph estimate in [Cuts](Cuts.md) allows arbitrary powers at the Euler prime and requires an exponent bound elsewhere. We remove the latter bound **conditionally**, using the rational case of a logarithmic frame inequality formulated in the December 2026 release of [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). We use the derivative operators inside that development. We have not audited a proof of the frame inequality. No automorphy or reciprocity assertion is needed.

## 1. The result

Let $N>1$ be odd with exactly one prime $E$ occurring to an odd exponent. Write
$$
 a_p=v_p(N),\quad W_p=a_p\log p,\quad S_a(x)=\sum_{i=0}^a x^i,\quad
 L=\log N,\quad \sigma(N)/N=U/D
$$
in lowest terms. On the primes other than $E$, called ordinary primes, draw $v_q(S_{a_p}(p))$ arrows $p\to q$, each of weight $\log q$.

**Theorem 1.** Assume (F) below. Fix integers $b,h\ge1$. Delete any individual arrows of total weight $B$. Suppose each strongly connected component of the remaining graph has at most $b$ vertices and each path in its condensation meets at most $h$ components. Then
$$
                       \boxed{L\ll_{b,h}1+\log D+B.}
 \tag{1}
$$

There is no restriction on the exponents, incoming degrees or the number of components. All arrows involving $E$ are free. The assertion also holds with the additional cost $\sum W_p$ for any ordinary vertices discarded before testing the graph.

For an odd perfect number $D=1$. For an odd harmonic number with $\tau(N)\equiv2\bmod4$, there is exactly one odd exponent and $D\le U\le\tau(N)$, since $U\mid\tau(N)$. Here $\log\tau(N)=o(L)$ by bounding $a+1\le2^a\le p^{\epsilon a}$ for all sufficiently large $p$, and using $a+1\le1+L/\log 3$ for the finitely many smaller primes.

In either family the following hold for large $N$ under (F).

* Every partition of the ordinary primes into sets of at most $b$ vertices cuts at least $c_b L$ in arrow weight, by deleting all arrows between sets.
* For each fixed $b$, even after deletions of total weight $o(L)$, vertices reaching more than $b$ ordinary vertices carry at least $c'_b L$. Discard those vertices and use (1) with both bounds equal to $b$.

The constants are positive and may depend arbitrarily on the indicated bounds. These statements do not exclude a large connected graph.

## 2. The exact height input

Use rational log height $h(x)$ and $d(x)=\log\operatorname{den}(x)$ in lowest terms, with $d(0)=0$. A sequence scale $H$ tends to infinity. Work in the field of rational sequences of height $O(H)$ modulo equality on a nonprincipal ultrafilter. All estimates and limits refer to that filter. Its subfield $F$ of elements of height $o(H)$ is relatively algebraically closed by the rational root bound after clearing denominators. A finite tuple of nonzero elements is **sparse** when the log radical of the union of its numerator and denominator supports is $o(H)$.

For a finitely generated subfield $K$ over $\mathbb Q$ of transcendence degree $r$, fix a basis $D_1,\ldots,D_r$ of its rational derivations over $\mathbb Q$ as a $K$-vector space. Choose a finite collection of tuples $u=(u_i)_{i=1}^r$ of nonzero elements with nonzero
$$
                        J(u)=\det(D_j u_i/u_i)_{ij}.
$$

**Hypothesis (F).** At each place of $\mathbb Q$ choose any one of these tuples, denoted $u(v)$, allowing the choices to vary with the sequence index. Using the usual absolute values, assume
$$
 \log |J(u(\infty))|_\infty+
 \sum_{\ell\ {\rm prime}}\left(
 \log |J(u(\ell))|_\ell-
 {\bf 1}_{\exists i:\, |u_i(\ell)|_\ell\ne1}\log\ell
 \right)\le o(H).
 \tag{2}
$$
The inequality means the normalized upper limit is at most zero.

This is the specialization at degree one of [frameSum and FrameVojta](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) with error $C(1+\log|\operatorname{disc}|)$, and the determinant is [Pair.logJacobian](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/Statement.lean#L21-L53). To see the specialization, choose 1 and nonzero field generators as projective coordinates, and the constant boundary equation 1. Include the finite test set required for each fixed $\epsilon$, all displayed functions and their inverses in a finitely generated $\mathbb Q$-algebra. Evaluation is well defined at indices in the filter by finite generation of its relation ideal. The projective height is $O(H)$ independently of $\epsilon$ and the discriminant is 1. Let $\epsilon$ decrease after taking the limit. This uses only a fixed finite set of frames in each application. We explicitly assume (2), without treating the definition of a proposition as a proof.

## 3. Denominators of derivatives

Let $t_1,\ldots,t_r$ be algebraically independent over $F$ and sparse. Extend the derivations $\partial_j=t_j\partial/\partial t_j$ killing $F$ uniquely to algebraic extensions inside our field of sequences.

**Lemma 2.** For $y$ algebraic over $F(t)$,
$$
            d(\partial_j y)\le 2d(y)+o(H).
 \tag{3}
$$
If $y$ is nonzero and sparse, then $h(\partial_j y/y)=o(H)$.

**Proof.** We can assume $\partial_j y\ne0$. Descend the algebraic equation to a finitely generated subfield of $F$, with transcendence basis $b$ over $\mathbb Q$. In the field generated by this subfield, $t$ and $y$, take the derivations dual to the logarithmic differentials of $(b,t)$. They exist by separability. The baseline tuple $(b,t)$ has determinant 1. Replacing $t_j$ by $y$ gives determinant $\partial_j y/y$.

At finite primes where $|\partial_j y|_\ell>1$ use the replacement and use the baseline elsewhere, including at infinity. The local contribution in (2) at each finite prime is at least
$$
 \log^+|\partial_j y|_\ell-2\log^+|y|_\ell
            -{\bf 1}_{\ell\in\operatorname{supp}(b,t)}\log\ell .
$$
Indeed at a zero of $y$, division by $y$ gains at least $\log\ell$, and at a pole the extra charge is at most $\log |y|_\ell$. Summation gives (3). When $y$ is sparse choose the replacement at every place where its determinant has absolute value greater than one. The full truncation charge is $o(H)$, proving the height assertion. $\square$

In particular all fixed iterated derivatives of an integer sequence algebraic over $F(t)$ have denominator of log size $o(H)$. This holds for any fixed rational linear combination of these derivatives.

**Lemma 3.** Multiplicatively independent sparse elements modulo $F^\times$ are algebraically independent over $F$.

**Proof.** Otherwise take a maximal algebraically independent sublist $t$ and a remaining entry $y$. Lemma 2 gives $c_j=\partial_j y/y\in F$. Taking the norm from $F(t,y)$ down to $F(t)$ gives $\partial_j\log\operatorname{Norm}(y)=m c_j$ with $m$ the extension degree. Here $\partial_j\log$ denotes logarithmic differentiation only. Evaluating the logarithmic derivative of the rational function at $t_j=0$ gives its integral order there, so $m c_j\in\mathbb Z$. Thus $y^m\prod_jt_j^{-mc_j}$ has all relative derivatives zero, hence is algebraic over $F$ by characteristic zero, and belongs to $F$. This contradicts independence. $\square$

In particular $Y$ and $Y-1$ cannot both be sparse if $h(Y)$ is comparable with $H$. Indeed $Y$ is then transcendental over $F$, and any multiplicative relation would give a constant rational function of that indeterminate with nonzero order at zero or one.

## 4. A bound for exterior radicals

**Lemma 4.** Fix $b$. Let $z_i$ be at most $b$ distinct odd primes, with arbitrary positive even exponents $a_i$. Suppose
$$
 S_{a_i}(z_i)=T_i\prod_j z_j^{M_{ij}},\qquad
 T_i\in\mathbb Z_{\ge1},\quad M_{ij}\in\mathbb Z_{\ge0},\quad
 \sum_i M_{ij}\le a_j .
$$
Then
$$
            H=\sum_i a_i\log z_i\ll_b
                 1+\log\operatorname{rad}\left(\prod_i T_i\right).
 \tag{4}
$$
No internal predecessor or fixed direction for the exterior columns is required.

**Proof.** Suppose $H\to\infty$ and the $T_i$ are sparse. Fix the size by passage to a subsequence. Retain those indices $I$ with $\lambda_i=\lim(\log z_i)/H>0$. If there are none, choose a row of positive limiting weight divided by $H$. Then $Y=z_i^{a_i+1}$ and $Y-1=(z_i-1)S_{a_i}(z_i)$ are both sparse, contrary to Lemma 3. In the remaining case absorb all columns outside $I$ into the $T_i$ and drop the corresponding rows. The new $T_i$ remain sparse since there are boundedly many absorbed bases, each with $\log z_j=o(H)$. The exponents and internal entries on $I$ are bounded, so we fix them.

Let $Q=\operatorname{diag}(a_i)-M$ on the retained rows. Every nonempty subset has a column not completely filled from within it. Otherwise its product $m$ of prime powers divides $\sigma(m)$, impossible because $1<\sigma(m)/m<2$ eventually for a bounded number of growing primes. Thus $Q$ has nonnegative inverse. Indeed the matrix $M\operatorname{diag}(a_i)^{-1}$ is column substochastic and every column can reach a loss in the column evolution. Some common power contracts the column sums strictly.

Choose positive representatives $t_j$ of a multiplicative basis of the group generated by the $T_i$ modulo $F^\times$, using monomials in the $T_i$. This group is free abelian since it is finitely generated and relative algebraic closure excludes torsion. By Lemma 3 these sparse $t_j$ are algebraically independent. Write
$$
 T_i=e_i t^{\nu_i},\quad e_i\in F^\times,\qquad
 \beta_j=\lim(\log t_j)/H,\qquad v=Q^{-1}\nu .
$$
Taking real logarithms gives $Q\lambda=\nu\beta$, so $v_i\cdot\beta=\lambda_i>0$. Also $\sum_i\nu_i\cdot\beta>0$ since $Q\lambda$ is nonnegative and nonzero. The logarithmic Jacobian in the $z_i$ of the equations is
$$
      \operatorname{diag}\big(z_i S'_{a_i}(z_i)/S_{a_i}(z_i)\big)-M.
$$
It tends to $Q$ and is invertible in the sequence field. Relative differentiation over $F(t)$ therefore shows that every $z_i$ is algebraic over $F(t)$.

### Killing the terms of nonnegative size

At the actual positive real specializations put $U_i=\prod_j T_j^{(Q^{-1})_{ij}}$, so $\log U_i/H\to\lambda_i$. As in [Exit, Section 4](Exit.md), we have a convergent expansion
$$
 z_i=U_i f_i(U_1^{-1},\ldots,U_m^{-1}),\qquad f_i(0)=1
$$
with $m=|I|$. Indeed the normalized equations in the variables $f_i$ with $w_i=U_i^{-1}$ are
$$
               \sum_{j=0}^{a_i} w_i^j f_i^{a_i-j}
                      =\prod_l f_l^{M_{il}}.
$$
At $w=0,f=\mathbf1$ the Jacobian is $Q$. The actual solution lies on this analytic branch since $Q\log(z/U)$ has entries $-\log(S_{a_i}(z_i)/z_i^{a_i})\to0$.

Choose an integral vector $k$ close in direction to $\beta$ with all $v_i\cdot k>0$ and $\sum_i\nu_i\cdot k>0$. Set $\partial=\sum k_j\partial_j$. On varying $t_j$ to $t_j s^{k_j}$ near $s=1$, $U_i$ becomes $U_i s^{v_i\cdot k}$. The analytic derivative $s\,d/ds$ at 1 agrees to every fixed order with the specialization of $\partial$ by implicit differentiation and the nonzero Jacobian.

For each $i$ and nonnegative integer multi-index $l$ the corresponding series term has exponent vector $w=v_i-\sum_j l_jv_j$. Only finitely many indices have $w\cdot\beta\ge0$. Let $P_i$ be the monic polynomial whose distinct roots, taken without repetitions, are the rational numbers $w\cdot k$ for those indices. Then for some fixed $\epsilon>0$,
$$
                       |P_i(\partial)z_i|\le e^{-\epsilon H}.
$$
In fact all terms with nonnegative limiting size exponent are killed separately. At any fixed truncation every surviving term has strictly negative limiting size exponent. The discarded tail can be made $O(e^{-H})$ by first choosing the truncation degree large compared with $(1+\max\lambda_i)/\min\lambda_i$. The fixed derivatives multiply coefficients by at most a polynomial in the total degree, leaving positive radius of convergence. No independence of the real numbers $\beta_j$ is needed.

Lemma 2 gives $d(P_i(\partial)z_i)=o(H)$. A nonzero rational of this denominator cannot be so small. Thus $P_i(\partial)z_i=0$ in the sequence field.

### Returning to real points

For clarity, these differential identities give an actual solution for every positive $s$ at a sufficiently late specialization. For each $i$ form a finite sum $Z_i(s)$ of $s^\rho$ over the distinct roots $\rho$ of $P_i$. Choose its coefficients by matching $(s\,d/ds)^j$ at 1 to $\partial^j z_i$ for $0\le j<\deg P_i$. The Vandermonde matrix is invertible over $\mathbb Q$. All higher derivatives then agree by the same recurrence, since differentiating the identity $P_i(\partial)z_i=0$ preserves it. By the product rule,
$$
         S_{a_i}(Z_i(s))=T_i s^{\nu_i\cdot k}\prod_j Z_j(s)^{M_{ij}}
 \tag{5}
$$
holds as a Laurent polynomial identity in a fixed rational power of $s$. Indeed every Euler derivative of the difference vanishes at 1, and there are only finitely many exponents, so another Vandermonde matrix forces its coefficients to vanish. Thus we only specialize finitely many identities, and may choose an index with real coefficients and positive $T_i$.

For even $a$ the polynomial $S_a$ is positive everywhere on $\mathbb R$. In (5) any $Z_j$ with positive column sum $m_j=\sum_i M_{ij}$ cannot vanish for positive $s$. For $0\le m_j\le a_j$, the function $S_{a_j}(x)/|x|^{m_j}$ has positive infimum where defined, interpreting a zeroth power as 1. Multiply (5) and take absolute values. The product of these ratios must equal
$$
                 \left(\prod_i T_i\right)s^{\sum_i\nu_i\cdot k},
$$
which tends to zero as $s\downarrow0$. This proves (4). $\square$

## 5. At most one large power on a small base

We next control what happens if many rows point to the same prime. This step does not follow by summing (4), since that could charge the same prime many times.

**Lemma 5.** At a scale $H\to\infty$ consider a fixed finite nonempty number of rows with distinct ordinary primes $z_i$, all $W_i=a_i\log z_i$ having $W_i/H\to w_i>0$ finite. Suppose for a prime $P$ distinct from these labels that
$$
          S_{a_i}(z_i)=R_i P^{c_i}\prod_j z_j^{M_{ij}},
 \quad \sum_j\log R_j=o(H),\quad \sum_iM_{ij}\le a_j,
 \tag{6}
$$
with positive integral $R_i$ and nonnegative integral exponents. Then $\log P\asymp H$. After passing to limits at most one of the $z_i$ has $\log z_i=o(H)$.

**Proof.** Lemma 4 forces $\log P\gg H$, with some $c_i>0$, so $\log P=O(H)$ too. Pass to a subsequence with the $c_i$ fixed, $\log P/H\to\gamma>0$, and each $a_i$ fixed or tending to infinity. Let $J$ index the latter rows and $I$ the former. Write $X_i=z_i^{a_i}$, $B_{ij}=\lim M_{ij}/a_j$. For $j\in I$ fix the $M_{ij}$ as well. Taking logs gives
$$
                           (1-B)w=\gamma c.
$$
Every vertex reaches some positive $c_i$ along positive entries of $B$. Otherwise a nonempty closed set with $c_i=0$ would have exterior factors of total logarithm $o(H)$ in its equations, contradicting Lemma 4 on that set. The matrix with entries $B_{ij}w_j/w_i$ is therefore row substochastic with a path to loss from every row. Hence $1-B$ is invertible with nonnegative inverse.

For every $j\in J$ take the sparse tuple consisting of $X_j$ and all $z_j^{M_{ij}}$. Choose a multiplicative basis modulo $F^\times$ separately in each tuple. These bases together are multiplicatively independent modulo $F^\times$. Indeed a monomial from each tuple is a rational power product supported on its single prime, with integer exponent at each specialization. The distinct prime supports make cancellation of numerator or denominator between tuples impossible. If their product has small height, each does. By Lemma 3 the combined basis is algebraically independent over $F$.

For each $j\in J$ define a derivation $\delta_j$ killing $F$ and acting on each basis element $t$ of tuple $j$ by
$$
            \delta_j\log t=\lim\frac{\log t}{W_j}.
$$
Use zero on the other tuples. Here and below $\delta\log x$ means $\delta x/x$. To make sense of real scalars in this prescription, first take the individual log-dual derivations over $F$ on the basis. Extend them to the field generated also by $P$ and the $z_i$ by completing a transcendence basis and using separability. Evaluate the resulting finitely many differential identities on the sequence, **then** take the indicated real linear combinations of their values. We use only these evaluated linear identities. In particular the prescribed values on $X_j$ and $z_j^{M_{ij}}$ are exactly 1 and $B_{ij}$ respectively, by the fixed monomial relations modulo $F^\times$.

Let $u_i=\delta_j\log X_i$ for all $i$, so $u_l=[l=j]$ on $J$, and put $v=\delta_j\log P$. The logarithmic derivative of the left side of (6) equals $s_i u_i$, where
$$
 s_i=
 \begin{cases}
 z_i S'_{a_i}(z_i)/(a_i S_{a_i}(z_i)), &i\in I,\\
 z_i X_i/(z_i X_i-1), &i\in J .
 \end{cases}
$$
For the second line use $S_{a_i}(z_i)=(z_i X_i-1)/(z_i-1)$ and $z_i\in F$. No differentiation of a varying exponent is being performed. Both expressions tend to 1. On the right $R_i\in F$, every bounded-exponent column contributes $B_{il}u_l$, and the remaining columns contribute exactly $B_{ij}$. Consequently at the specializations
$$
                 (\operatorname{diag}(s_i)-B)u=cv .
$$
The matrix is invertible eventually. For every $j\in J$ we must therefore realize the corresponding coordinate vector on $J$ by a multiple of the **same** vector obtained by restricting $(\operatorname{diag}(s_i)-B)^{-1}c$. This is impossible for $|J|\ge2$. $\square$

## 6. Many disjoint groups with the same outside prime

For one prime $P$ consider any number of disjoint groups of at most $b$ ordinary prime labels, each satisfying the exact equations (6) and the column bounds, with $P$ outside all groups. Here we **do not** assume the error is small or individual weights comparable. Write $H_G=\sum_{i\in G}W_i$ and $r_G=\sum_{i\in G}\log R_i$.

**Lemma 6.** Outside a bounded number of groups depending only on $b$,
$$
                     \sum_{\text{remaining }G} H_G
                         \ll_b 1+\sum_G r_G.
 \tag{7}
$$

**Proof.** We claim there exist $H_0,A,\delta>0$ depending only on $b$ such that among groups with
$$
                  H_G>H_0,\qquad r_G<\delta H_G,
$$
all but at most one have a witness
$$
                       a_i\le A,\qquad P^{c_i}\ge z_i^{3/2}.
 \tag{8}
$$
If false take two disjoint groups failing (8) along a sequence with $H_0,A\to\infty$ and $\delta\downarrow0$. By (4) their weights are both comparable with $\log P$, since without any output to $P$ the groups cannot satisfy these conditions. Drop rows of negligible relative weight, absorbing their columns into the $R_i$ at cost $o(\log P)$ by column capacity. The union of the two retained groups has block diagonal internal matrix and satisfies Lemma 5. At least one retained group therefore has only bounded exponents. Pass to that group, fixing its data $a_i,M_{ij}$.

This group has no directed cycle. Indeed the set reachable from a cycle, including that cycle, has internal receipt in every column and no output to other retained vertices. Each nonempty subset has an unfilled column from within, since all these primes grow and its abundancy is strictly between 1 and 2. Thus [Exit, Theorem 1](Exit.md) applies to that reachable set with base $P$ and factors $R_i$ of total log height $o(\log P)$. It contradicts the positive relative weights. In the acyclic group take a sink. It satisfies $c_i\log P=a_i\log z_i+o(\log P)$ and $\log z_i\asymp\log P$, giving (8) since $a_i\ge2$. This proves the claim.

Decrease $\delta$ and increase $H_0$ as necessary so (4) gives $H_G\ll_b\log P$ in all these groups. Thus $c_i$ in (8) is bounded, since $\log S_{a_i}(z_i)\le H_G+\log 2$. For fixed $a_i,c_i$ the witness primes are distinct integers below $P^{c_i}$ with $z_i^{a_i+1}\equiv1\bmod P^{c_i}$. There are at most $a_i+1$ such residues by cyclicity of the units for odd $P$. For $P=2$ the bound $H_G\ll_b\log P$ already bounds the labels. Thus only boundedly many groups require exceptions. Groups with $H_G\le H_0$ have bounded total weight by distinctness of labels. The remaining groups are paid for by $r_G/\delta$. $\square$

## 7. Layers of the graph

Suppose (1), including its vertex-deletion variant, fails. Take a sequence with $L\to\infty$ and $\log D+B+X=o(L)$, where $X$ is the weight of discarded ordinary vertices. Then
$$
 \log U=\log D+\log(\sigma(N)/N)\le\log D+\log(1+L)=o(L).
$$
Trim any excess ordinary arrows to make column sums at most $a_q$. This costs at most $\log U$ by prime factorization. Keep the factors at $E$ separately. The total logarithm omitted from the ordinary row equations is $o(L)$, since all outside factors and excess copies cost at most $\log U$, columns at discarded vertices have capacity $X$, and deleted arrows cost $B$. Further deletion cannot increase the number of reachable vertices, but it could split components. We keep the original component blocks and their original layer assignment before trimming.

Remove sink components in successive layers of the condensation. There are at most $h$ layers and arrows between blocks go only to earlier layers. We prove inductively that in all processed layers the total weight outside a bounded number of vertices is $o(L)$. The empty collection starts the induction. We may pass to subsequences finitely many times.

Let $A$ consist of the boundedly many exceptional vertices in earlier layers. After fixing their number and passing to limits, keep only those with $W_p/L$ tending to a positive number. The others cost $o(L)$. Every outgoing factor from $A$ other than those in $A$ and at $E$ has total log cost $o(L)$, by the preceding trimming estimate and capacity of the other earlier vertices. Thus if $A$ is nonempty Lemma 5 applies at scale $L$ with $P=E$. In particular $\log E\asymp L$, and at most one member of $A$ has $\log p=o(L)$. If $A$ is empty the set $A\cup\{E\}$ has just one member anyway.

After taking limits, at most one member of $A\cup\{E\}$ therefore has $\log p=o(L)$. For each of the others the exponent is bounded since $\log p\gg L$. The number of current blocks sending a factor to any such member is bounded by the column capacities. At $E$ the total number of copies is at most $a_E+\log U/\log E$, also bounded when $\log E\gg L$. Put all these blocks among the exceptions. They contain a bounded number of vertices.

Apply Lemma 6 to all remaining blocks of the current layer, with the one possible small-log member as $P$. If none exists take $P=E$ with zero output in those blocks. Their exterior costs $r_G$ sum to $o(L)$ by column capacity at the other earlier vertices and the global omission estimate. Hence the induction holds for the current layer. The use of one outside prime here allows unbounded incoming degrees.

Finally all but boundedly many prime powers, including $E$ among the exceptions, have total weight $o(L)$. This is impossible. To see it directly, let $m$ be the product of the boundedly many powers of positive limiting relative weight and $w=N/m$. Then $\log w=o(L)$ and $\sigma(m)/m=Uw/(D\sigma(w))$ has log height $o(L)$. Its difference from the product of $p/(p-1)$ over primes of $m$ with $\log p=o(L)$ is exponentially small in $L$, by the geometric sum formula. The latter product has log height $o(L)$, so equality follows by clearing denominators. A nonempty product has negative 2-adic valuation whereas $\sigma(m)/m$ has odd denominator. The empty product equals 1 whereas $m>1$. This contradiction proves (1). $\square$

## 8. Dependencies and limits

The proof uses (F) for the two choices of logarithmic frames in Lemma 2 and the earlier common-base argument [Exit](Exit.md) in Lemma 6. The other steps are given here. The contraction argument for a bounded set is related to [Escape, pages 12–16](Escape.pdf). The analysis requires fixed finite tuples, and the degree of the differential operators used to eliminate terms has no uniform bound here as the number of rows grows. In particular (1) gives no contradiction for an arbitrary sequence of growing components or an unbounded number of layers. This draft has not been formally verified or peer reviewed.
