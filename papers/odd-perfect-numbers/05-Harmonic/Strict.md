# Distinct suppliers of a large maximal prime

**Jacob Sussman** · AI-assisted proof draft for review

Assume the rational logarithmic frame inequality [(F) in Jets, Section 2](Jets.md#2-the-exact-height-input) from this [source formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79). We have not audited its proof. We use the relative pluriform construction of [Rays, Lemma 3](Rays.md#3-a-relative-curve-argument) and the geometric inputs of [Branches](Branches.md). All the arithmetic results below that depend on them are conditional.

## 1. A gap for repeated prime factors

Write $S_a(X)=1+X+\cdots+X^a$. For an odd integer $N>1$ with at most one prime occurring to an odd exponent, set
$$
 L=\log N,\qquad a_p=v_p(N),\qquad
 D=\frac{N}{\gcd(N,\sigma(N))},\qquad
 m_{pq}=v_q(S_{a_p}(p))\quad(p,q\mid N\text{ prime}).
$$
A prime $p$ with $m_{pq}>0$ is called a supplier of $q$. Write $\operatorname{rad}(n)$ for the product of distinct prime divisors of $|n|$ for $n\ne0$.

**Theorem 1.** Assume (F). For every $\epsilon>0$ there are $\delta>0$ and $N_0$ such that for $N>N_0$ as above with $D<N^\delta$, the following hold.

1. For every $p\mid N$ with $p\ge N^\epsilon$,
$$
          \log\operatorname{rad} S_{a_p}(p)
                 \ \ge\ (a_p-1+\delta)\log p .                    \tag{1}
$$
2. Whenever $q\mid N$, $q\ge N^\epsilon$ and $m=m_{pq}\ge2$,
$$
                            p\ge q^{m-1+\delta}.                   \tag{2}
$$
3. If the largest prime $q$ of $N$ satisfies $q\ge N^\epsilon$, exactly $a_q$ distinct primes supply $q$, each once.

The number of primes and the exponents elsewhere are unrestricted. The conclusion applies in particular to hypothetical odd perfect numbers, where $D=1$. The condition on $q$ in part 3 is essential to the argument. We do not know that the largest prime must be at least any fixed power of $N$.

Compare the two-input result of [Fibre, Lemma 2](Fibre.md#4-a-two-prime-estimate-including-exceptional-curves), which treats simultaneous small radicals on adjacent inputs. Here the strict gain in (1) concerns each individual large input. The ordinary one-variable calculation with (F) gives only $(a_p-1)\log p-o(L)$. At that level a double contribution from a prime just below the largest one on the log scale could still occur.

## 2. A returning prime

As in [Rays](Rays.md), take the field $\Omega$ of rational sequences of log height $O(H)$ along a nonprincipal ultrafilter at a scale $H\to\infty$. Its subfield $F$ of height $o(H)$ is relatively algebraically closed. Write $\lambda_x=\lim(\log x)/H$. A large prime is an odd prime sequence with $0<\lambda_x<\infty$. Give each large prime in use a fixed positive exponent $a_x$ at its position, at most one odd. Draw $x\to y$ if $y\mid S_{a_x}(x)$ on the filter.

**Lemma 2.** Assume (F). Suppose $x$ lies on a fixed nonempty cycle of large primes. If $f\in\mathbb Z[X]$ is squarefree of degree $d\ge1$ with $f(0)\ne0$ and no positive real root, then
$$
                 \lim\frac{\log\operatorname{rad} f(x)}H
                           >(d-1)\lambda_x.                         \tag{3}
$$
In particular we can take $f=S_{a_x}$.

**Proof.** Suppose the left side is at most the right side. Start at $x$, with $x$ and $f(x)$ both inverted. Adjoin the labels in order round a simple cycle through $x$ and the integral quotients $S_{a_z}(z)/z'$ along its edges, including the last return. The entire allowed truncation cost from the inverses is
$$
 B=\log x+\log\operatorname{rad} f(x)
               \le d\log x+o(H)=\log|f(x)|+o(H).                   \tag{4}
$$
We first claim that all the labels are algebraic over $F(x)$.

Suppose there is a last transcendental step $y$ after $x$. Let the base be the locus of the prefix before $y$ over $F$. Let $\beta$ be the wedge of $d\log x$ and the $d\log z$ at the transcendental steps of that prefix after $x$. Both
$$
                             \beta,\qquad \beta/f(x)
$$
are logarithmic top forms on a compatible smooth compactification with reduced normal crossings boundary. Indeed on the initial projective line $dx/x$ and $dx/(xf(x))$ are logarithmic with the indicated punctures and infinity. The latter is a constant linear combination over a splitting field of logarithmic differentials by partial fractions. Carry both forms through the divisor adjunction of [Branches, Section 3](Branches.md#3-adding-a-divisor). At an interior divisor where a newly adjoined divisor coordinate vanishes, the previous form has zero restriction because the image is over a proper zero locus. At the boundary the logarithmic wedge description suffices. This also gives the two forms on the total locus, by wedging with $d\log y$ and pulling back through the remaining algebraic adjunctions.

Consider the smooth complete curve of the last step and all later coordinates over the relative algebraic closure of the base field in the total field, marking exactly their poles. Use the base extension as in [Rays, Section 4](Rays.md#4-coming-back-to-the-ray). One can scale the finite generators to be integral over the prefix ring before adjoining inverses, then clear negligible denominators, so this extension adds no cost. If the curve has positive log canonical degree, [Rays, Lemma 3](Rays.md#3-a-relative-curve-argument) gives two relative pluriforms of degree $m$ with quotient $R$ transcendental over $F$. Use the same pair with both base forms above. Dividing the resulting four log pluricanonical sections by the first gives projective coordinates
$$
                       [1:R:f(x)^{-m}:R f(x)^{-m}].
$$
The argument of [Branches, Lemma 2](Branches.md#2-logarithmic-forms-and-the-frame-inequality) bounds their projective height by $m B+o(H)$. Indeed the same charts bound the maximum of any fixed finite list of local coefficients, and adapted projective charts at the prime divisors of $xf(x)$ cost at most $B$ in total. This height is exactly $h(R)+m h(f(x))$ by factoring the local maxima and using the product formula. Equation (4) gives $h(R)=o(H)$, a contradiction.

Thus the curve has nonpositive log canonical degree. The coordinate $y$ is a nonconstant unit on the geometric generic affine curve, since its product with the cofactor belongs to the base field and is nonzero. There must be at least two punctures, hence genus zero and exactly two punctures. We detail the derivative argument to ensure that the cost (4) remains available when taking projections.

Let $\partial=y\,d/dy$ over the base, extended by separability. For every nonzero element $w$ of the total field with $\partial w\ne0$, and $b(w)$ the log of its reduced denominator, we have
$$
         b(\partial w)\le2b(w)+o(H),\qquad
                       v_x(\partial w)\ge v_x(w).                 \tag{5}
$$
Use the prefix and total chart frames of [Branches, Lemma 3](Branches.md#3-adding-a-divisor), relative to $\beta$ and $\beta\wedge d\log y$ respectively. For either frame the log determinant at each place is bounded below by
$$
                         \log^+|1/f(x)|_v-e_v,
                       \qquad \sum_v e_v=o(H),\quad e_v\ge0.
$$
Indeed the two local coefficients of the two forms in each chart are bounded by $\exp(e_v)$ as in Branches, and differ by the factor $1/f(x)$. The sum of the positive terms is $h(f(x))$. The union of the baseline charges costs at most $B+o(H)$, with common small coefficient slots appended throughout. By (4) the remaining budget for any additional gains is at most $o(H)$.

Use the total frame except at finite places where $|\partial w|_v>1$, taking there the prefix frame followed by $w$. The latter determinant has the additional factor $\partial w/w$. At a zero of $w$ this pays its own extra charge. At a pole the loss from division and charge together is at most twice the log pole size. This proves the first bound in (5) by (F). For the second bound use the replacement only at $x$. This prime is already budgeted in $B$, so a pole of $\partial w/w$ would give a further gain at least $\log x$, impossible. We used projective charts at $x$, which is an inverted coordinate.

On the two-punctured curve choose $u$ with $y=u^e$ after extension of the base constants, choosing a positive real root at the sequence point. All remaining coordinates are Laurent polynomials in $u$. A rational polynomial in $\partial$ projects onto any one term by interpolation at the finitely many eigenvalues $j/e$. Each projected term of an integer coordinate lies in the sequence field and has negligible log denominator by (5). Starting with $S_{a_y}(y)$, successive outputs have nonzero constant terms in $F$. Indeed when factoring such an output, the two lowest terms multiply to that constant. Since both have negligible log denominator, each has negligible height and lies in $F^\times$, forcing its exponent to be zero. For an even exponent the next output has positive constant. For an odd exponent at $y$ it has constant one, and at a later input that input divides an everywhere positive even-exponent output, so has positive constant by its sign at the actual point. Its coefficients are real since each term is real and $u$ is positive. This is the constant term argument of [Rays, Section 4](Rays.md#4-coming-back-to-the-ray).

The output giving the return is divisible by $x$. By (5) its projection onto the nonzero constant is still divisible by $x$, impossible for an element of $F^\times$. This proves the claim of algebraicity.

### The algebraic case

Now **omit both inverses**. Take the normalized complete curve $C$ of the labels and the integral edge quotients. By [Branches, Lemma 2](Branches.md#2-logarithmic-forms-and-the-frame-inequality) it has genus zero and at most two geometric punctures, the poles of the affine coordinates. Each puncture is a pole of $x$. Otherwise there are two, the unique pole of $x$ and one other point, both individually rational over $F$. Their difference is principal on a genus-zero curve by Riemann–Roch. The resulting nonconstant function and its inverse are regular on the normalized affine curve, hence integral over the affine coordinate ring. Their log denominators are negligible by the monic equations, forcing the function to belong to $F$, impossible.

There is a ramification point of $x$ above a finite positive real value. To see this work over a real closure containing the sequence point. On the real component of the open curve containing that point, every input is positive. An even-exponent output has no real zero, so neither does its successor, whose sign is fixed. If there is an odd-exponent input, its predecessor has even exponent and so the odd-exponent input is positive, making its own output positive too. Thus $x$ has a positive minimum on that component. Indeed at any removed endpoints $x$ tends to positive infinity, and a component without endpoints is compact in the semialgebraic sense. Equivalently the genus-zero curve over this real closed field has a point, hence is a projective line, and one can apply the extremum theorem for rational functions on closed bounded intervals by real closed field transfer. The minimum is an interior critical point since $x$ is nonconstant.

Write $n=\deg x$ and let $s$ be the number of geometric poles. Riemann–Hurwitz gives total ramification $2n-2$, of which $n-s$ is over infinity and at least one more lies away from infinity and all roots of $f$. Hence the reduced union $B'$ of the poles and the zeros of $f(x)$ satisfies
$$
 k=\deg(K_C+B')\ \ge\ -2+s+dn-(n+s-3)=(d-1)n+1.
$$
On the genus-zero curve $n(K_C+B')\sim kx^*(\infty)$ by equality of degrees. Take a section with zero divisor $kx^*(\infty)$ and multiply it by $x^k$ to obtain a second section. Their quotient has height $k\log x$. The chart estimate now uses only the extra inverse $1/f(x)$, giving
$$
                k\log x\le n\log\operatorname{rad} f(x)+o(H).
$$
This contradicts the assumed upper bound and proves (3). $\square$

For bounded cycle length and bounded exponents the positive gain as a fraction of $\log x$ is uniform for sufficiently large $x$ with a fixed $f$. Otherwise take a countersequence at scale $H=\log x$, fixing the cycle shape and exponents on a subsequence. Every vertex is large on this scale by the fixed paths in both directions.

## 3. A path from a growing exponent

**Lemma 3.** Assume (F). Let $Y=r^n$, with $r$ an odd prime, $n\to\infty$ and $\log Y\asymp H$. Let $x_1\mid Y-1$ start a fixed simple path of large primes ending at $x$, with exponents as in Section 2. Put $a=a_x$. For some positive integer $b$ fixed on the filter,
$$
 \begin{aligned}
  \lim H^{-1}\log\operatorname{rad} S_a(x)&\ge(a-1+1/b)\lambda_x,\\
  \lim H^{-1}\sum_{\ell:\ v_\ell(S_a(x))=1}\log\ell
                      &\ge(a-2+2/b)\lambda_x .                    \tag{6}
 \end{aligned}
$$

**Proof.** Start with $Y,Y^{-1}$ and adjoin the path vertices and their cofactors in the preceding outputs. Use [Branches, Sections 3–4 and 6](Branches.md#3-adding-a-divisor). There is a last transcendental input $z$, possibly $Y$ itself. Over the algebraic closure of the field before that step, the subsequent labels and cofactors are polynomials in $u$ with $z=u^e$. Here $u$ is the positive root at the sequence point. Each later polynomial has nonzero constant in $F$, and each individual evaluated term lies in $\Omega$. The final output has nonzero constant including in the case of an odd exponent, by [Branches, Section 6](Branches.md#6-the-odd-exponent).

All these polynomials in fact have coefficients algebraic over $F$. The first output after $z$ has this property. At each factorization all roots belong to the algebraic closure of $F$, and the nonzero constant in $F$ fixes the scalar. Induction proves the assertion. In particular for a nonzero evaluated term $w=c u^j$, $c^e=w^e/z^j$ belongs to $F$ by relative algebraic closure.

If $z$ is a large prime, its integer valuation gives $e\mid j$. Thus each coefficient is in $F$, and we can write $x=P(T)$ with $T=z$ and $P\in F[T]$, including $P(T)=T$ if $z=x$. If $z=Y$, use $T=r^{\lfloor n/e\rfloor}$. Then $Y/T^e\in F^\times$ and $w/T^j\in F$ by taking $e$th powers, so again $x=P(T)$. In both cases $b=\deg P>0$ and $\log x=b\log T+o(H)$.

Set $G=S_a(P(T))$ as a polynomial. It has degree $ab$ and nonzero constant. Since $S_a$ is squarefree in characteristic zero,
$$
                   \deg\gcd(G,G')\le\deg P'=b-1.
$$
Indeed $S_a'(P)$ is relatively prime to $G$. The product of the distinct monic irreducible factors has degree at least $(a-1)b+1$. The product of just the factors of multiplicity one has degree at least $ab-2(b-1)$, since a multiplicity $j\ge2$ costs $j-1\ge j/2$ in the gcd.

Apply [Splitting, Section 3, (9)](Splitting.md#3-tools-for-passing-to-a-larger-ring) to these squarefree products when nonconstant. Its hypotheses here are a last transcendental split with the preceding chart frames, or the sparse variable $T$ itself when $z=Y$. In the first case the proof uses exactly the frames of [Branches, Lemma 3](Branches.md#3-adding-a-divisor) for the path prefix through $z$. In the second case $T$ is sparse of positive normalized log. Clear denominators in $F$ and adjust the sign as needed. Each squarefree product of degree $k$ contributes $k\log T+o(H)$ to its log radical. Specializations of coprime factors can have common primes only among those dividing the denominators and the nonzero resultant after clearing, of total log radical $o(H)$. The overall scalar in $F^\times$ also has negligible support. Thus the first product gives the radical bound. For the second, remove primes of these exceptional sets and repeated primes in the squarefree product's value, also of total log radical $o(H)$ by the same estimate. All surviving primes have valuation exactly one in $S_a(x)$. This gives (6). $\square$

## 4. Passing to arbitrary numbers of prime factors

**Proof of Theorem 1.** Work first with any sequence having $L\to\infty$, $\log D=o(L)$, on the scale $H=L$. Write $\sigma(N)/N=U/D$ in lowest terms. Since $\sigma(N)/N\le1+\log N$, $\log U=o(L)$ as well.

Order the prime powers by decreasing $a_p\log p$ and retain positions of positive limiting share of $L$. Their shares are summable, even if some of the log size of $N$ escapes these positions. Upon passage to the filter each retained position either has fixed exponent and a large prime label, or a growing exponent and prime log $o(L)$. For any large $q\mid N$, the column is filled exactly,
$$
                             \sum_p m_{pq}=a_q .
$$
Indeed $q$ divides neither $U$ nor $D$. Every supplier is among boundedly many positions, by $\log q\le a_p\log p+\log 2$. All its positive contributions are therefore included in the limit.

Every large $x\mid N$ is on a fixed cycle of large primes or reachable by a fixed path from a retained growing exponent. For clarity, consider all large ancestors of $x$, including $x$. If any of their suppliers has growing exponent we have the stated path, starting with a prime divisor of $r^{a_r+1}-1$. Otherwise all ancestor columns are filled internally. Each internal row sends at most $a_p\lambda_p$ by testing finite lists of divisors of its output. Summing and using the column equalities forces equality at every row. In particular every incoming edge to $x$ is on a cycle. Otherwise the set reachable internally from $x$ would have an incoming edge and no outgoing edge, violating summability and balance. This is the ancestor argument of [Faces, Section 5](Faces.md#5-no-concentration-assumption-for-a-single-large-prime).

By Lemmas 2 and 3 every such $x$ satisfies
$$
             \lim L^{-1}\log\operatorname{rad} S_{a_x}(x)
                          >(a_x-1)\lambda_x.                         \tag{7}
$$
For any retained growing exponent $a_r$, $Y=r^{a_r+1}$ is sparse and $\log(Y-1)-\log\operatorname{rad}(Y-1)=o(L)$ by the one-variable frame replacement $Y\mapsto Y-1$ at primes of $Y-1$. In particular such a row cannot supply a large prime twice.

If $m_{pq}=m\ge2$ for large $q$, the supplier $p$ must therefore be large as well. The multiplicity is bounded since $q$ is large. Removing the extra copies of $q$ gives
$$
        (m-1)\lambda_q\le a_p\lambda_p
                -\lim L^{-1}\log\operatorname{rad} S_{a_p}(p)
                <\lambda_p.                                         \tag{8}
$$
This already excludes a repeat at the largest prime if it is large.

For uniformity, if no positive $\delta$ worked for fixed $\epsilon$, take counterexamples with $N\to\infty$ and proposed $\delta\to0$. Then $\log D=o(L)$. After choosing the failed assertion on a subsequence, the prime witnessing its failure is large, of share at least $\epsilon$ in prime log. A failure of (1) contradicts (7), a failure of (2) contradicts (8), and part 3 follows from exact filling and absence of repeats. This proves Theorem 1. $\square$

## 5. Missing roots at the largest prime

Use the sequential hypotheses of Section 4 and suppose the largest prime $q$ has $\lambda_q>0$. Write $n_x=a_x+1$. Suppose $n=n_q=\ell^k$ is a fixed power of an odd prime $\ell$. Put $g=\gcd(n,q-1)$ and set $b=g-g/\ell-1$ if $\ell\mid g$, and $b=0$ if $g=1$. Here $g$ is fixed on the filter. Put
$$
  \mathcal H=\{x\mid N:\ x\text{ prime},\ n_x\text{ is not a power of }\ell\},
 \qquad
  \mathcal A=\{x\mid N:\ x\text{ prime},\ n_x\text{ is a power of }\ell,\ n_x>n\}.
$$
Write $w(\mathcal U)=\lim L^{-1}\sum_{x\in\mathcal U}a_x\log x$.

**Corollary 4.** Under (F),
$$
        w(\mathcal H)+\frac{w(\mathcal A)}{n-1/\ell}
                           \ \ge\ (n-1-b)\lambda_q.              \tag{9}
$$
In particular $n-1-b\ge n/\ell$. If $\mathcal H$ has negligible log weight, at least $n-1-b$ distinct suppliers have strictly larger exponents than $q$ does, and each of these has limiting prime-power weight at least $(n-1/\ell)\lambda_q$. If both sets on the left have negligible log weight, this rules out the sequence.

**Proof.** There are exactly $n-1$ distinct suppliers, all below $q$, by Theorem 1. For a supplier $x$ of $\ell$-power length let $e_x=\max(1,n_x/n)$. The order of $x$ modulo $q$ is a nontrivial power of $\ell$ dividing $n_x$. In particular such a supplier requires $\ell\mid g$.

First set aside suppliers of $\ell$-power length with $x^{e_x}>q$. They must be in $\mathcal A$. Each satisfies
$$
          a_x\log x>(n-n/n_x)\log q\ge(n-1/\ell)\log q .
$$
There is no equality $x^{e_x}=q$ by unique factorization. For the remaining suppliers of $\ell$-power length, $x^{e_x}<q$ is a nonidentity $g$th root of unity modulo $q$, since raising it to the $n$th power gives one, and it lies strictly between one and $q$. Distinct such prime powers are distinct representatives.

Of these representatives at most $b$ come from $x\equiv1\bmod\ell$. Indeed if $g>1$, include the representative 1 and split the $g$th roots in the multiplicative group modulo $q$ into cosets of the subgroup of order $\ell$. In each coset at least one least positive representative fails to be $1\bmod\ell$. Otherwise the sum of the $\ell$ representatives is a positive multiple of both $\ell$ and $q$, since the sum of a coset is zero modulo $q$. It is strictly less than $\ell q$, impossible. Subtracting the representative 1 gives the bound $b$. If $g=1$ there is no such supplier at all.

For each remaining supplier of $\ell$-power length we have $x\not\equiv1\bmod\ell$. Its entire input weight $a_x\log x$, up to $o(L)$, comes from $\mathcal H$. Indeed if $x\ne\ell$, an output of $\ell$-power length cannot be divisible by $x$, by the order test including the case of a base congruent to 1. At $x=\ell$ lifting the exponent bounds the contribution of each $\ell$-power length by $\log n_y$ in log weight. Their sum is $o(L)$. For $y$ above any fixed threshold $M$ use $\log n_y\le a_y$ to bound this part by $L/\log M$, and the finitely many smaller $y$ give $O_M(\log L)$. Finally the reduced numerator and denominator cost $o(L)$.

Thus these remaining suppliers each require at least $\log q-o(L)$ of input from $\mathcal H$, since $q\mid S_{a_x}(x)$. Direct suppliers from $\mathcal H$ also require at least $\log q$ each in output. These demands on the outputs of $\mathcal H$ are disjoint, being counted at the different primes $x$ and at $q$. The total log output of $\mathcal H$ is at most its log weight plus $\log(1+L)$ by the harmonic sum bound. Combining these counts proves (9) and the separate assertion about the suppliers when $w(\mathcal H)=0$. $\square$

## 6. Two cube roots and a second column

**Corollary 5.** Under (F), suppose again that $q$ is the largest prime and $\lambda_q>0$. Suppose $n=n_q$ is odd and divisible by 3. It need not be a prime power. Set
$$
 \mathcal E=\{p\mid N:\ p\text{ prime},\
                   n_p\nmid n\ \text{or}\ (3\mid n_p\ \text{and}\ n_p\ne n)\}.
$$
Then
$$
                              w(\mathcal E)\ge\lambda_q.             \tag{10}
$$
If the total weight of lengths failing to divide $n$ is negligible, at least $\lambda_q$ of the weight must come from proper divisors of $n$ that are divisible by 3. For example at $n=15$ the lengths $15$ and $5$ together leave at least $\lambda_q$ of the total normalized weight outside them.

**Proof.** If any supplier of $q$ belongs to $\mathcal E$, its own log weight is at least $\log q-\log2$ and we are done. Otherwise Theorem 1 gives $n-1$ distinct odd primes below $q$, each a nonidentity $n$th root modulo $q$. These exhaust the nonidentity roots. In particular $q\equiv1\bmod n$.

Let $x>y$ be the representatives of the two primitive cube roots among those suppliers. Both lengths must equal $n$ because the orders divide their lengths and these primes are outside $\mathcal E$. The sum $1+x+y$ is divisible by $q$ and strictly between zero and $2q$. Thus
$$
                         1+x+y=q,\qquad x>q/2.
$$
In particular $\lambda_x=\lambda_q$. Every supplier of $x$ has multiplicity one, by (8) and maximality of $\lambda_q$, with growing exponents handled as in Section 4. If one is exceptional, it already supplies the weight claimed in (10).

Otherwise the $n-1$ suppliers of $x$ all have lengths dividing $n$. They occupy distinct residue classes modulo $x$. Indeed they are odd primes at most $q<2x$, and two different representatives of the same class would differ by the odd number $x$. None is 1 modulo $x$, since then $x$ would divide its length, bounded by $n$. Thus the nonidentity $n$th roots modulo $x$ are also exhausted and $x\equiv1\bmod n$.

Consequently $y=q-1-x\equiv-1\bmod n$, giving $\gcd(y-1,n)=1$ as $n$ is odd. Also $q\mid y^2+y+1$ implies $\lambda_y\ge\lambda_q/2$. Hence $y$ is large and no length dividing $n$ can supply it, by the order test. Its entire column of $n-1$ copies comes from $\mathcal E$. The harmonic sum bound on those outputs gives
$$
                         w(\mathcal E)\ge(n-1)\lambda_y
                                        \ge\lambda_q .
$$
This proves (10). $\square$

### Consequence for an individual balanced component

In the setting of [Faces, (1)](Faces.md#1-arithmetic-setting-and-results), an infinite strongly connected balanced component cannot have constant length $n$ when $n$ is an odd prime power or an odd multiple of three, under (F). Choose a prime $q$ of maximal normalized log in the component, breaking ties by actual order. This is possible by summability. Every fixed label in the component is at most $q$ on the filter, and each relevant column is filled exactly by finitely many suppliers inside it. Lemma 2 gives (8) directly on each edge by using a cycle through its source. For a prime power length every label is $1\bmod\ell$ by its incoming edge, and the coset count at $q$ gives strictly fewer than $n-1$ suppliers. For a multiple of three repeat the proof of Corollary 5 through the contradiction at $y$. The argument requires only finitely many comparisons at once. This statement concerns a component inside the graph, so there may be many different exponents elsewhere.

## 7. Finite checks and limitations

The [check script](source/Strict-source/verify.mjs) tests 677 groups and 2,445 cosets at primes at most 3,000. Of 207 cube-root pairs tested, 15 consist of two odd primes. The script tests the second-column congruence whenever both relevant primes are 1 modulo the chosen length. It also checks the polynomial degree calculation in (6) on 1,038 examples over the field with 101 elements, including 45 non-linear inputs where the degree loss reaches $b-1$. The degrees tested are less than the characteristic. These checks illustrate the calculations and cannot verify the characteristic-zero geometry, (F), or the passage to an unbounded family.

No effective value of $\delta$ or $N_0$ is given. The graph may have no prime with positive limiting log share. Even when there is such a prime, mixed lengths can still supply its column subject to the constraints above. If the largest prime is the unique prime of odd exponent, Sections 5 and 6 do not apply to its length. The argument gives no contradiction for an individual finite odd perfect number. This draft has not been formally verified or peer reviewed.
