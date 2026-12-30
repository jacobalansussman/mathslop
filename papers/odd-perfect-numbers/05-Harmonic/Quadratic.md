# A fixed algebra for the quadratic characters of divisor sums

**Jacob Sussman** · AI-assisted proof draft for review

The permutation algebra in [Fibre](Fibre.md) grows with the candidate number. Here we construct a family with **one fixed integral algebra** for any fixed number of selected paths. The construction retains the parity of local multiplicities. We evaluate a boundary case of the actual shtuka boxes and determine the information it retains at the index scale.

We assume the [logarithmic frame inequality (F)](Jets.md#2-the-exact-height-input) for the arithmetic estimates in Sections 1 and 2. Section 3 uses the definitions in [constantterm/gln, revision 9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). Section 4 gives an exact calculation and a separate asymptotic conditional on quadratic GRH. We have not verified proofs of these inputs. [Finite checks](source/Quadratic-source/verify.mjs) address the elementary character and chart computations only.

## 1. Primes occurring exactly once

Take a chain as in [Branches, Theorem 1](Branches.md) at scale $H$, including the one-odd-exponent option there. For its terminal output $A$ assume the terminal exponent $a\ge 2$ or use the empty chain with $A=Y-1$. Define
$$
                   J_1(A)=\prod_{\ell:\,v_\ell(A)=1}\ell .
$$

**Theorem 1.** Under (F), $\log J_1(A)\gg H$ along every such sequence. At a nonempty chain with $a\ge3$ one has
$$
           \liminf\frac{\log J_1(A)}{\log A}\ \ge\ \frac{a-2}{a}.
$$
The positivity assertion includes the case $a=2$.

**Proof.** Work on a nonprincipal ultrafilter with the fields of [Branches](Branches.md). Use the last transcendental step $q$, the derivative $D_q$, and the parameter $t$ normalized to $q=t^b$ there. We have $A=G(t)$ where either $G(X)=X^b-1$, or $G(X)=S_a(P(X))$ for a nonconstant polynomial $P$. In either case $G(0)\in F^\times$. Its coefficients are algebraic over the small field $F$. Indeed the initial polynomial in the parameter has coefficients in $F$. At each subsequent factorization the factors have constant terms in $F^\times$ by [Branches, Section 4](Branches.md), and dividing a polynomial over $\overline F$ with this normalization keeps the coefficients in $\overline F$. The operators on terms satisfy $D_q(c_jt^j)=(j/b)c_jt^j$.

Let $J(X)$ be the product of the simple linear factors of $G$ normalized by $J(0)=1$, and $B=G/J$. If $G=S_a(P)$ and $d=\deg P$, every multiple root of multiplicity $m$ consumes at least $m-1$ zeros of $P'$ counted with multiplicity, since $S_a$ has distinct roots. Hence the total degree contributed by the multiple roots is at most $2(d-1)$, so
$$
                         \deg J\ge (a-2)d+2.
$$
In the empty case every root is simple.

We spell out why these simple roots of a polynomial yield primes of multiplicity one in the evaluated integer. The coefficients of $G(tT)$ are projected terms in the original sequence field by rational interpolation in $D_q$. The coefficients of $J(tT)$ and $B(tT)$ are in that field too, by polynomial gcd and division there. Explicitly, for $R=G(tT)$ remove $\gcd(R,R')$ and then remove from the resulting squarefree part its gcd with $\gcd(R,R')$. Normalize at zero. Each nonzero coefficient $u_j$ at degree $j$ satisfies
$$
                           u_j^b/q^j\in F^\times
$$
by relative algebraic closure, since it is a constant algebraic over $F$ after taking this ratio. Thus all have negligible log denominator. Leading term dominance gives
$$
           \log|J(t)|=\frac{\deg J}{b}\log q+o(H),\qquad
           \log A=\frac{\deg G}{b}\log q+o(H).
$$

Exclude primes of total log radical $o(H)$ supporting the small ratios above, the integer $b$ and the analogous small ratios for the two nonzero resultants of $J(tT)$ against $B(tT)$ and $T\,dJ(tT)/dT$. Indeed substitution $X=tT$ multiplies each unscaled resultant by a fixed power of $t$, so its $b$th power divided by the corresponding power of $q$ belongs to $F^\times$. The excluded primes contribute $o(H)$ to positive valuations of $J(t)$ by [Branches, (1)](Branches.md), since $A=J(t)B(t)$ and $B(t)$ has negligible log denominator.

Outside this set, at primes dividing $q$ we have $J(t)$ a unit since its constant is 1 and all higher terms have positive valuation. Elsewhere both resultants are units. Thus at the remaining primes of positive valuation of $J(t)$, both $B(t)$ and $D_q J(t)$ are units, using the identity
$$
           bD_qJ(t)=\left.T\,\frac{dJ(tT)}{dT}\right|_{T=1}.
$$
Use the base log frame followed by $J(t)$ at these primes, and the ordinary selected frames elsewhere as in the proof of [Branches, Lemma 3](Branches.md). Its determinant gains $v_\ell(J(t))\log\ell$ over the base contribution, at cost at most $\log\ell$ beyond the negligible charges. Thus (F) bounds the total excess valuation over one here by $o(H)$. Primes of multiplicity at least two contribute at most twice that excess. All surviving primes occur exactly once in $A$. This gives
$$
                   \log J_1(A)\ge\frac{\deg J}{b}\log q-o(H).
$$
The estimates hold on every filter. A subsequence on which the relative contribution tends to zero would contradict the positive degree bound on its own filter. $\square$

## 2. Several paths and the missing copies

Choose $k\ge1$ such outputs $A_j$ from chains with distinct prime bases at the root, at the common scale $H$. Here $k$ is fixed. For the empty path we may also use the actual divisor sum $(Y-1)/(p-1)$ since $\log(p-1)=o(H)$. Put
$$
    B_j=\prod_{\substack{\ell:\ v_\ell(A_j)=1\\
                          \ell\nmid A_i\text{ for every }i\ne j}}\ell ,
    \qquad d_j=\prod_{\ell:\,v_\ell(A_j)\ \mathrm{odd}}\ell .
$$
Theorem 1 and [Branches, (2)](Branches.md) imply $\log B_j\gg H$ for every $j$, since the log gcd losses are negligible. For every nonempty subset of indices, the product of its $d_j$ has squarefree part of log size comparable to $H$. The corresponding quadratic characters are therefore independent, even after multiplying any product by a rational squareclass represented by a number of height $o(H)$.

If the $A_j$ are actual distinct rows of an odd perfect number, let $E$ be its unique odd-exponent prime and $T=\sigma(N)$. Every prime in $B_j$ other than $2,E$ needs another copy from an unselected row. The sets of these primes are disjoint, so the loss in the equivariant rank calculation of [Fibre, Section 2](Fibre.md) satisfies
$$
       \log\frac{T}{\operatorname{lcm}_{p\mid N}\sigma(p^{a_p})}
          \ge \sum_{j=1}^k\log B_j-\log(2E).
$$
More precisely only one of the $B_j$ can lose $E$. For $k\ge2$ the loss is therefore $\gg H$, even for a large Euler prime. The same conclusion for $k=1$ requires control of that exception or another argument.

## 3. The fixed family in the released definitions

Set $G=\{\pm1\}^k$ and $m=2^k$. At each index let
$$
       \eta(g)=\left(\frac{g(\sqrt{d_j})}{\sqrt{d_j}}\right)_{j=1}^k
$$
for $g$ in the absolute Galois group of $\mathbb Q$. It is onto for all sufficiently late indices. In fact an odd prime of $B_j$ ramifies in the $j$th quadratic field and is unramified in every other one, giving the individual sign change on inertia. Discard finitely many initial indices. Use the fixed algebra and varying representation
$$
      R=\mathbb Z_2,\qquad O=R[G],\qquad
      \rho(g)=\chi_2(g)[\eta(g)],\qquad
      \operatorname{tr}(z)=m\,z_1 ,
$$
where $\chi_2$ is cyclotomic, brackets denote basis elements, and $z_1$ is the identity coefficient. The trace is the trace of left multiplication. These data meet [GalRep and Shtuka.Small](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28226-L28300) for the [index](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L27732-L27760) with a nonprincipal ultrafilter and $U=\max(1,H)$.

* Take the full Galois group and $S$ consisting of $0,2,3$ and all prime factors of the $d_j$. Continuity follows from the characters, and the action is unramified outside $S$. The sum of logs of $S$ is $O(H)$ for the fixed chains and scale comparisons, with the real log convention at zero, hence polynomial in $U$.
* The algebra is finite free of rank $m$. The trace pairing is $m$ times a permutation matrix on the group basis, nondegenerate over $\mathbb Z_2$ even though $m$ is a nonunit.
* One lift of each sign vector gives a unit multiple of each basis element, so the frame exponent is zero. In fact **every** spanning frame of size $m$ hits all basis elements modulo 2. The union of its depth-one congruence classes is the entire group.
* At a good prime $r$, the trace is either $mr$ or zero by the [arithmetic Frobenius convention](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L15299-L15307). The trace bound holds with denominator one and a constant depending only on $k$.

For each individual index one also obtains [Positive.Motive](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28592-L28626) by using the same trace and group inversion as involution. The square relation is $\rho(g)\rho(g)^*=\chi_2(g)^2$, and the constant family meets the smallness bound for any index. The statement about the varying family above is separate.

## 4. What the diagonal box measures

Fix one index. For $n\ge1$ let
$$
 X=\exp((\log n)^2),\qquad
 \mathcal W=\{r\ \text{prime}: X\le r\le e^{1/2}X,\ r\notin S\}.
$$
For a nonempty window write
$$
 w_g=\frac{\sum_{r\in\mathcal W:\,\eta(\operatorname{Frob}_r)=g}(\log r)/r}
             {\sum_{r\in\mathcal W}(\log r)/r}.
$$
For an empty window take all weights zero, consistent with division by zero in the definitions. This is exactly the normalization in [raw, spread, tensor and shtuka](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28265-L28288), because the frame set is the full group, the signs are conjugacy invariant and the [measure](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L27618-L27655) gives a common Haar mass per underlying prime.

**Proposition 2.** In a heighted place system satisfying the released axioms, for every $s>0$ the box at $(n,n)$ is the chart on the $m$ coordinates of $O/2^n O$ in the group basis with coefficient vector $(-m w_g)_{g\in G}$. The squared second-moment norm is
$$
                   m^2 n\log 2\sum_{g\in G}w_g^2 .
$$

**Proof.** At $t=n$ the [base box](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28072-L28087) reads the entire residue with coefficient $-1$ and a constant digit with coefficient zero. Under the tensor identification, the mark at $r$ inserts the base on the single axis $g=\eta(\operatorname{Frob}_r)$ multiplied by the unit $r$. This inclusion is split. The marked flag has coefficient $-1$ on that axis and zero on the others. Indeed the product embedding adds a zero flag on the quotient, by the direct sum chart rule. Under any chosen additive splitting in the definition of along, the equivalence relation selected between coefficients $-1$ and 0 is equality modulo that axis. Below or at $-1$ it is full equality, and above 0 it is universal. These three relations are unaffected by the unit and the splitting. The [chart congruence and transport axioms](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L27889-L27908) therefore give one common chart.

The normalized weights are simple functions of the place. The [Harder–Narasimhan chart rule](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28017-L28029) integrates the coefficients. Positive scalar multiplication scales the chart coefficients by the event formula. The rank multiplier in spread is $m$ and the positive scale $s$ cancels. Finally the [Gaussian chart law](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L27835-L27843) assigns each independent coordinate variance $n\log 2$. This gives the formula. $\square$

### A conditional asymptotic

Use quadratic GRH explicitly. This is the ordinary analytic hypothesis suggested by the one-dimensional quadratic case of the release's [Artin zero statement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22706-L22714). We are not asserting a formal deduction from [the challenge declaration](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37684).

If $n\asymp H$ then, for every fixed $B>0$,
$$
                   \max_g|m w_g-1|=O_B(H^{-B}).
$$
Indeed every nontrivial sign character of $G$ pulled back along $\eta$ is a nonprincipal quadratic character of conductor $Q$ with $\log Q=O(H)$. At the indicated window $X$ grows faster than every power of $H$. Apply the [GRH prime sum estimate in the proof of Proposition 2.1 here](https://doi.org/10.4153/CJM-2010-047-9),
$$
                  \sum_{r\le x,\ r\ {\rm prime}}\chi(r)\log r
                       \ll \sqrt{x}\log^2(Qx),\qquad x>(\log Q)^6 .
$$
Partial summation on the window gives an error $O(X^{-1/2}\log^2(QX))$. Deleting the remaining excluded primes costs $O(H/X)$. The denominator tends to $1/2$ by the prime number theorem and partial summation, so the result follows by character orthogonality.

Let $M(n)$ denote the squared norm in Proposition 2, taking zero for an empty window as in the zero-weight convention. For every fixed $C>0$,
$$
                \sup_{1\le n\le CH}
             \frac{|M(n)-mn\log 2|}{H}\ \longrightarrow\ 0.
$$
Indeed the preceding estimate is uniform for $\epsilon H\le n\le CH$. Below that range use $M(n)\le m^2n\log2$, then let $\epsilon$ decrease.

### An estimate for the partial readings

For $0\le t\le n$, compare the equipartition reading $R$ that retains the high digits and the quotient by the marked axis with the corresponding reading $R'$ using the unit 1 and the coordinate splitting. For each fixed quotient coordinate $y$, changing to the actual insertion at prime $r$ sends the input $x$ to $rx+c(y)\bmod 2^n$ in that axis. An interval of $2^t$ consecutive inputs meets at most $r+1$ output blocks of length $2^t$, by bounding the span before reduction modulo $2^n$. Both readings have the same entropy. Thus
$$
             2\operatorname{ent}(R\wedge R')-\operatorname{ent}(R)
                   -\operatorname{ent}(R')\le 2\log(r+1)
$$
by conditioning on the first reading. The [distance axiom for readings](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L27896-L27903) gives distance at most $10000\sqrt{2\log(r+1)}$ between their positive reading flags. This is $O(1+\log n)$ in the window, hence $o(\sqrt H)$ uniformly for $1\le n\le CH$. The estimate concerns these individual positive readings before applying the Harder–Narasimhan operation.

## 5. Implication for the odd perfect problem

The arithmetic gives large, independent squareclasses. The fixed-algebra construction detects them at ramified primes. On the diagonal, its normalized squared norm has the same leading term for every such family of the same rank under quadratic GRH. This statistic therefore cannot distinguish perfect candidates from other inputs having the same independence and conductor bounds.

There is no deduction here of the full [LangTheoremOverIntegers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28702-L28710) conclusion. In particular the diagonal calculation does not check the closed quotient or equality of the indicated subgroups for $t<n$. There the split between low and high digits matters. Multiplication by an odd unit can create a carry into the high digits. Also, $k$ is fixed, and parity loses all even multiplicities.

The [check script](source/Quadratic-source/verify.mjs) uses the unrelated test rows $13,993,381$ from $(3^3-1)/2$, $S_2(31)$ with $31\mid5^3-1$, and $S_2(19)$ with $19\mid7^3-1$, respectively. The square $(3^5-1)/2=121$ is a negative control. It checks character inversion in five finite windows and 528,416 pairs of residue points under units and changes of splitting in rank two. The computed ratio $M(n)/(mn\log2)$ ranges from about 1.3094 at $n=9$ to 1.0015 at $n=26$ in this example. These are finite calculations on test inputs, with no claim that they form a perfect number or prove an asymptotic. This draft is conditional and has not been peer reviewed or formally verified.
