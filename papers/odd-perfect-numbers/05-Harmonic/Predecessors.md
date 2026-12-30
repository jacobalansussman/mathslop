# Disjoint trees of suppliers near the largest prime

**Jacob Sussman** · AI-assisted proof draft for review

[Strict](Strict.md) separates repeated copies at a prime $q$ when $\log q$ is a positive fraction of $\log N$. Here we work instead on the scale of the largest prime $P$. The ratio $\log P/\log N$ can tend to zero. A repeated contribution near the top from a bounded exponent forces a tree of predecessors. Even trees belonging to different such sources cannot merge at any fixed depth. We count their combined demand on the rest of the number.

The arithmetic results assume [(F) in Jets, Section 2](Jets.md#2-the-exact-height-input). We use this [source formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) as a hypothesis. We have not audited its proof. The argument also uses [Rays, Lemma 3](Rays.md#3-a-relative-curve-argument) and the geometric inputs of [Branches](Branches.md).

## 1. An estimate on the scale of the largest prime

Let $N$ run through odd numbers with at most one prime occurring to an odd exponent. Write
$$
 \begin{gathered}
 L=\log N,\quad P=\max_{p\mid N}p,\quad H=\log P,\quad
 a_p=v_p(N),\quad W_p=a_p\log p,\\
 S_b(X)=1+X+\cdots+X^b,\quad S_p=S_{a_p}(p),\quad
 m_{pq}=v_q(S_p),\quad D=N/\gcd(N,\sigma(N)).
 \end{gathered}
$$
All labels $p,q$ in sums are prime factors of $N$. Suppose $H\to\infty$ and $\log D=o(L)$. The denominator condition holds for odd perfect numbers and for odd harmonic numbers with $\tau(N)\equiv2\bmod4$ as in [Forks, Section 1](Forks.md#1-statement). Put
$$
       t=\lim_{C\to\infty}\limsup_N
                       \frac1L\sum_{p:W_p>CH}W_p .
$$
Thus $t$ measures the weight in individual prime powers whose log sizes exceed arbitrarily large multiples of the log of the largest prime. For $\delta>0$ and a fixed integer $A\ge1$ set
$$
 \begin{aligned}
 \mathcal R_{\delta,A}=\{p:\ &a_p\le A,\quad\log p\ge(1-\delta)H,\\
                   &\log\operatorname{rad} S_p\le(a_p-1+\delta)H\},\\
 M_\delta&=\sum_{\substack{p,q:\ \log q\ge(1-\delta)H\\m_{pq}\ge2}}
                           m_{pq}\log q.
 \end{aligned}
$$
The radical counts each distinct prime once. $M_\delta$ counts **all** copies on a repeated contribution from the same row, including the first.

There is a smaller exceptional quantity. Define
$$
 s=\lim_{\eta\downarrow0}\lim_{C\to\infty}\limsup_N
       \frac1L\sum_{\substack{p,q:\ W_p>CH,\ \log q\ge(1-\eta)H\\m_{pq}=1}}\log q
       \ \le\ t .
$$
Only single copies arriving near the top from these very large prime powers count here. The inequality follows since $\sum_p(\log S_p-W_p)\le\log(1+L)$.

**Theorem 1.** Under (F),
$$
 \boxed{\displaystyle
 \lim_{\delta\downarrow0}\limsup_N\frac1L\sum_{p\in\mathcal R_{\delta,A}}W_p
             \le\min(s,1/2),\qquad
 \lim_{\delta\downarrow0}\limsup_N\frac{M_\delta}{L}\le\min(s,1/3).}           \tag{1}
$$
In fact writing $R_{\delta,A}=\sum_{p\in\mathcal R_{\delta,A}}W_p$, we have
$$
            \lim_{\delta\downarrow0}\limsup_N
                       \frac{2R_{\delta,A}+M_\delta}{L}\le1.
$$
Both left sides of (1) vanish if $s=0$, for example for uniformly bounded exponents. The second estimate allows arbitrary exponents. The denominator in (1) is the log size of the whole number. There is no assertion that a fixed fraction of it must occur at these large primes.

## 2. The local statement

Use the field $\Omega$ of rational sequences of log height $O(H)$ along a nonprincipal ultrafilter at scale $H\to\infty$. Its subfield $F$ of height $o(H)$ is relatively algebraically closed. Write $\lambda_z=\lim\log z/H$ for positive $z$. All prime labels below are odd with $0<\lambda_z\le1$. The valuation at such a prime is integer valued on nonzero elements of $\Omega$, trivial on $F$.

Call a prime $x$ a **root** for this discussion if $\lambda_x=1$ and for some fixed $a\ge1$,
$$
       f_x=S_a,\qquad
       \log\operatorname{rad} f_x(x)=(a-1)H+o(H).                    \tag{2}
$$
This refers to the starting point of a backwards search. A step from $w$ to a supplier $y$ requires $w\mid S_b(y)$ for a fixed positive even integer $b$. We write $y\to w$ in the direction of divisibility. We count paths of labels and disregard different witnesses $b$ for the same step.

**Theorem 2.** Under (F), the following hold for all fixed finite paths backwards from such roots.

* On each path every label has normalized log size one. The labels of the path are algebraically independent over $F$. All the indicated contributions have multiplicity one.
* Every label $y$ at positive depth satisfies, for every fixed $j\ge1$,
$$
                  \log\big(S_j(y)/\operatorname{rad}S_j(y)\big)=o(H).
                                                                      \tag{3}
$$
* No label occurs on two different backwards paths as their final vertex, including paths from different roots and paths of different lengths. Here distinct roots mean different primes.

Thus the union is a forest oriented toward its roots. The claim of algebraic independence is along each path. Siblings are allowed to have algebraic relations.

For a direct application take $q$ with $\lambda_q=1$ and $q^2\mid S_a(x)$ with $a$ fixed. The one-variable estimate
$$
           \log\operatorname{rad} S_a(x)\ge(a-1)\log x-o(H)
$$
follows from [Forks, (3)](Forks.md#2-the-height-inputs). Removing a copy of $q$ from $S_a(x)$ forces $\lambda_x=1$ and (2). There are exactly two copies and no other repetition of positive log weight. This implication does not assume the divisibility equations at the other primes.

## 3. Keeping the height estimate when adding a supplier

We build finite affine loci over $F$, using the actual algebraic relations of the rational sequences. Their fields are the fields generated by the coordinates over $F$. We retain all prime labels as regular coordinates. We invert certain entries, called the marked entries. Let $B$ denote the sum of $\log\ell$ over primes where one of the marked entries is a nonunit, counted once per prime. Apart from inverses all our coordinates have reduced denominator of log size $o(H)$.

Start with a point. The constructions below maintain a nonzero top form $\beta$ and a finite list of polynomials $f_i(X_i)=S_{a_i}(X_i)$ evaluated at independent label coordinates, one polynomial per such step. On a compatible proper smooth resolution over the affine locus and a smooth projective compactification with reduced normal crossings boundary, all of
$$
             \beta_I=\beta\big/\prod_{i\in I} f_i(X_i)
                \quad(I\text{ any subset})
$$
are logarithmic top forms, regular on the resolved interior. We also maintain
$$
                            B\le \sum_i h(f_i(X_i))+o(H),             \tag{4}
$$
where $h$ is rational log height. The sum on the right is the sum over all places of
$$
                         b_v=\sum_i\log^+|1/f_i(X_i)|_v.
$$

These properties imply an estimate we use repeatedly. The chart construction of [Branches, Lemma 2](Branches.md#2-logarithmic-forms-and-the-frame-inequality), with all coefficients of the $\beta_I$ on the same charts, supplies logarithmic frame determinants relative to $\beta$ with
$$
                  \log |J_v|_v\ge b_v-e_v,\qquad
                       e_v\ge0,\quad\sum_v e_v=o(H).                \tag{5}
$$
Indeed the maximum absolute coefficient relative to $\beta$ is $\exp(b_v)$. The union of charges is contained in the marked support apart from primes of total log size $o(H)$. At marked primes use adapted projective charts. Elsewhere use integral charts, with exceptional coefficients and the appended small field basis handled as in Branches. Thus (4) and (F) leave only $o(H)$ available for further gains. This applies separately on each fixed locus, including after the algebraic extensions below.

At a specified label $w$ with $\lambda_w=1$, a charge $\log w$ can be paid even if $w$ is not in the marked support. In this case resolve the divisor of the regular coordinate $w$ as well. The integral lift reduces into this divisor. Keep a vanishing local parameter in the base frame and translate the others to units. All the $\beta_I$ are ordinary regular forms there, so their coefficients in this logarithmic frame have an extra factor of the vanishing parameter. Thus (5) gains at least $\log w$, covering the charge. This is the adapted chart argument of [Branches, Lemma 3](Branches.md#3-adding-a-divisor). Exceptional small coefficients cannot involve a prime of positive normalized log. The same option applies at each of finitely many different labels.

Here are the constructions.

**Algebraic adjunction.** An algebraic coordinate with negligible log denominator can be added by pulling back the forms and keeping the old marks. To include a finite algebraic extension inside $\Omega$, scale generators to be integral over the old coordinate ring before adjoining inverses. Monic equations give negligible log denominators. Use compatible resolutions as in [Rays, Section 4](Rays.md#4-coming-back-to-the-ray).

**New root.** For a root $x$ transcendental over the present field, mark $x$ and $f_x(x)$ and wedge with $d\log x$. The charge added is at most $aH+o(H)$ by (2). Both $d\log x$ and $d\log x/f_x(x)$ have only logarithmic poles on the marked line, since $f_x$ is squarefree and $f_x(0)=1$. Include $f_x$ in the list. A root already algebraic can just be adjoined by the preceding construction.

**New supplier.** Suppose $z$ is transcendental over the field $A$ of the present locus and supplies a label $w$ there with $\lambda_w=1$, so $w\mid f(z)$ for $f=S_b$ with $b$ fixed and even. In the last slot take the ordinary derivative $\partial_z$ killing $A$. At infinity choose $z$, costing $\log z$. At $w$ use $f(z)$ with its charge already covered as above. The derivative $f'(z)$ is a unit at $w$ by the fixed nonzero discriminant. At all other primes use a unit translate $z$ or $z+1$. Thus (5) and (F) imply
$$
                         v_w(f(z))\log w\le\log z+o(H).
$$
Hence $\lambda_z=1$ and the multiplicity is one. The same calculation forbids a transcendental supplier from supplying **two different** labels of normalized log one in this base. Use the corresponding polynomial at each of those two primes.

We can now extend the construction. Mark $z$ and the integer $f(z)/w$, adjoining that cofactor. The new cost is at most
$$
                  \log z+\log(f(z)/w)=h(f(z))+o(H).
$$
Wedge $\beta$ with $d\log z$ and add $f$ to the list. To check the divided forms, $d\log z/f(z)$ has at worst logarithmic poles at the boundary, as is seen by partial fractions over a splitting field. In the interior $z$ is a unit. Where $f(z)=0$, both $z$ and $f'(z)$ are units over the characteristic-zero ground field and
$$
   \beta_I\wedge\frac{d\log z}{f(z)}
        =\frac{1}{zf'(z)}\,
                    \beta_I\wedge d\log\big(f(z)/w\big) .
$$
Indeed the term containing $d\log w$ vanishes in a wedge with the base top form. The right side is regular there by the cofactor mark. This verifies (4)–(5) after the step, including when $w$ itself was an algebraic adjunction without an inverse.

## 4. The last supplier is a polynomial parameter

**Lemma 3.** Let $A$ be a field built in Section 3. Suppose $z$ is a new transcendental supplier of $w$ as there. Every $u\in\Omega$ algebraic over $A(z)$ with negligible log denominator is a polynomial in $z$ with coefficients algebraic over $A$ in $\Omega$.

**Proof.** Put $\partial=w\,\partial_z$, killing $A$, and extend to algebraic elements by separability. The baseline at the new step can be taken with last derivation $\partial$ rather than $\partial_z$. Its last determinant at infinity is $w/z$, with log absolute value $o(H)$. At $w$ the last determinant $w f'(z)/f(z)$ is a unit and the charge is covered by the prefix as in Section 3. Elsewhere unit translates give units. In particular there is no loss of order $H$ at any place.

For $v$ algebraic over $A(z)$ let $d(v)$ denote the log of its positive reduced denominator, with $d(0)=0$. We have
$$
                         d(\partial v)\le2d(v)+o(H).                \tag{6}
$$
Indeed where $|\partial v|_\ell>1$ use $v$ in the last slot. Division by $v$ pays the extra charge at a zero, and at a pole the loss including the charge is at most twice the log pole size. The prefix frames remain unchanged, so (F) gives (6).

Let $E=A(z,u)$ and take the relative algebraic closure $K$ of $A$ in $E$, finite over $A$. On the smooth complete curve $C$ of $E/K$ mark the poles of $z$ and $u$. We can mark **every finite ramification point of the function $z$** as well, by adjoining coordinates of negligible arithmetic log denominator. Indeed normalize the affine $z$-line in $E$ over $K$. At each finite ramified closed point choose a uniformizer $v$ in its affine ring, from the maximal ideal outside its square. It is integral over $K[z]$, hence over $A[z]$. Scale it by a nonzero element of the uninverted prefix ring to make it integral over that ring with $z$ adjoined, by clearing the fixed coefficients of a monic equation. This scale is a constant on the curve. The resulting $v$ has $d(v)=o(H)$ by the monic equation, so $d(\partial v)=o(H)$ by (6). But $\partial v$ has a geometric pole of order $e-1$ at a point of ramification index $e>1$, by differentiating in the uniformizer. Adjoin these finitely many derivatives and mark all their poles as well.

We explain why the resulting curve has genus zero and at most two geometric marks. Extend the prefix by scaled generators of $K$ as in Section 3. Use the total locus with $z,u$ and the extra derivatives, **without** inverting $z$ or its cofactor at this last step. Only the prefix marks cost anything to first order. The generic fiber of the resolved interior avoids the marked points since all these coordinates are regular there. If the marked curve has positive log canonical degree, apply [Rays, Lemma 3](Rays.md#3-a-relative-curve-argument) with the same two relative pluriforms $\alpha_0,\alpha_1$ of degree $m$ to each $\beta_I$. Their quotient $R=\alpha_1/\alpha_0$ is transcendental over $F$. The projective height of the resulting list of sections is
$$
                        h(R)+m\sum_i h(f_i(X_i)).
$$
This follows by taking local maxima over the two relative forms and all subsets $I$ independently. The chart argument of [Branches, Lemma 2](Branches.md#2-logarithmic-forms-and-the-frame-inequality) bounds the height by $m B+o(H)$, contradicting (4). Since $z$ has a pole we obtain genus zero and at most two marks.

Write $n=\deg z$. Two geometric poles would use both marks and account for $n-2$ of the total ramification $2n-2$, leaving finite ramification without a mark. Thus there is a single pole. Suppose there is also one finite mark. Riemann–Hurwitz forces all $n-1$ finite ramification there, so the mark is the only point over its value $c$. This remains true for $n=1$. Both marks are individually rational over $K$, so $c\in K$ and $z-c$ is a unit on the generic open curve.

In this case the forms
$$
                            \beta_I\wedge d\log(z-c)
$$
are logarithmic on the total model. Along horizontal interior divisors use the generic unit assertion. Along vertical interior divisors the possible residue vanishes since the base forms are regular and the image has smaller dimension than the base. At the boundary logarithmic poles suffice. This is the vertical-divisor argument of [Rays, Section 3](Rays.md#3-a-relative-curve-argument).

Relative to $\beta\wedge dz/w$, the chart determinant bound for these forms is (5) with the additional term $\log|w/(z-c)|_v$. Select these charts where that term is positive and the baseline from the start of this proof elsewhere. Both prescriptions use only the prefix marked support to first order, with any separate charge at $w$ paid by the adapted prefix chart when the baseline is used there. Consequently (F) gives
$$
                              h(w/(z-c))=o(H).
$$
This would put $z$ in $K$, impossible. There is just one mark and no finite ramification. Riemann–Hurwitz gives $n=1$. Thus $E=K(z)$ and $u$ has only a possible pole at infinity, proving the lemma. $\square$

**Propagation.** If $z$ is such a transcendental supplier, any prime $r$ with $z\mid S_c(r)$ for fixed even $c>0$ is transcendental over $A(z)$. Otherwise $r$ and the integer cofactor are polynomials in $z$. In the resulting polynomial identity, setting $z=0$ gives a real zero of $S_c$, which is impossible. Here the constants lie in the ordered field $\Omega$. Thus once a backwards path takes a transcendental step, all subsequent ordinary steps are transcendental.

## 5. Separating the trees

First consider a root $x$ and a first step $z\to x$. We claim $z$ is transcendental over $F(x)$. Otherwise use the curve of $x,z,S_b(z)/x$ with no inverses. The algebraic case of [Strict, Lemma 2](Strict.md#the-algebraic-case) applies. Its use of a cycle was only to ensure positivity of $x$ on the real component, which follows here from the single even-exponent arrow. More explicitly the normalized curve has genus zero and at most two punctures by [Branches, Lemma 2](Branches.md#2-logarithmic-forms-and-the-frame-inequality). Every puncture is a pole of $x$, since otherwise the difference of the two rational punctures would yield a nonconstant unit and its inverse, both with negligible log denominator. On the real component through the actual point $x$ has a positive minimum since $S_b$ has no real zero and all removed endpoints are poles of $x$. This gives a ramification point away from the poles and the zeros of $f_x(x)$. The Riemann–Hurwitz and two-section calculation in Strict gives
$$
              \log\operatorname{rad} f_x(x)
                  \ge(a-1+1/\deg x)\log x-o(H),
$$
contradicting (2). Thus the first step is transcendental. Propagation and Section 3 now give the entire single-path independence and size conclusions, excluding loops too.

To prove (3) take a new transcendental supplier $z$ of $w$ as in Lemma 3. At primes other than $w$ dividing $S_j(z)$, replace the last slot by $S_j(z)$ using $\partial=w\partial_z$. The gains after the extra charges total at least
$$
           \sum_{\ell\mid S_j(z),\,\ell\ne w}
                     (v_\ell(S_j(z))-1)\log\ell-O_j(1).
$$
Use the replacement only if favorable. The fixed Bézout identity for $S_j,S_j'$ bounds the common valuation loss. At $w$ both $S_b$ and $S_j$ divide the squarefree polynomial $S_{\operatorname{lcm}(b+1,j+1)-1}$, which takes valuation one there by the new supplier estimate applied to this polynomial. If necessary the same determinant calculation works with odd exponent, since it only needs a fixed nonzero discriminant. Thus $w$ makes no contribution to the excess. This proves (3) by (F). In particular a root cannot appear at positive depth from any root.

Next consider a proposed merger. Take two distinct paths from roots ending at the same vertex $z$ with minimal sum of lengths. Both paths have positive length, and $z$ supplies different preceding labels $w,w'$, since otherwise the two paths could be shortened. Build the first path up to and including $w$ and denote its field by $A$. Then $z$ is transcendental over $A$.

The issue is whether adding the second root $y$ could already make $z$ algebraic. When $y$ is algebraic over $A$, including the case of a common root, this cannot happen. Suppose then that $y$ is transcendental over $A$ and $z$ algebraic over $A(y)$. It follows that $y$ is algebraic over $A(z)$. Every intermediate label on the second path is algebraic over $A(y)$. Otherwise the first transcendental step, after building the enlarged base by Section 3, would propagate up to $z$. Thus all the labels and integral quotients on this second path are algebraic over $A(z)$.

By Lemma 3 they are polynomials in $z$ over algebraic base constants. We may use the compositum of the finitely many coefficient fields in $\Omega$. The parameter $z$ stays transcendental over this algebraic extension of $A$, so all identities are polynomial identities over an ordered field. In particular $y=P(z)$ for a nonconstant polynomial $P$ with real coefficients in the ordered sequence field. It is everywhere positive over the real closure, since it divides an everywhere positive even-exponent output and is positive at the actual argument.

We compare the last slot of Lemma 3 with the root calculation for $y$. Put
$$
            R_y=\frac{f_y(y)}{\operatorname{rad} f_y(y)},
                   \qquad \partial=w\,\partial_z .
$$
Then $\log R_y=H+o(H)$ by (2). We claim
$$
                             \partial y/R_y\in F^\times.           \tag{7}
$$
The derivative is nonzero by transcendence and separability. At infinity the $y$ slot gives $\log|\partial y/R_y|+o(H)$ since $\log y=H+o(H)$. At primes of $f_y(y)$ use that polynomial value in the last slot. After a possible extra charge, the resulting last contribution is at least
$$
 \log|\partial y|_\ell+(v_\ell(f_y(y))-1)\log\ell
                            -v_\ell(f_y'(y))\log\ell .
$$
For precision the derivative loss can be truncated at $v_\ell(f_y(y))$ by also allowing a unit translate of $y$ in that slot. Thus the total loss is bounded by the fixed resultant, and the first two terms give $\log|\partial y/R_y|_\ell$. At other finite places a unit translate of $y$ gives that same log contribution. Use these choices where $\log|\partial y/R_y|_v$ is positive, and the baseline of Lemma 3 elsewhere. All are normalized by the same base form and $\partial$, with the same prefix charge allowance as before. Hypothesis (F) gives $h(\partial y/R_y)=o(H)$, proving (7).

Now $f_y(y)/\partial y$ has negligible log denominator by (7), since $R_y$ divides $f_y(y)$. The quotient belongs to the algebraic extension of $A(z)$ as well. By Lemma 3 it is a polynomial in $z$. Since $\partial y=wP'(z)$, this forces the polynomial divisibility
$$
                             P'\mid f_y(P).
$$
An everywhere positive nonconstant real polynomial has a positive minimum, also over a real closed field. Evaluating at a minimizing point contradicts $f_y>0$ on positive arguments. This proves that $z$ stays transcendental over $A(y)$.

Adjoin the second path up to $w'$. If all steps are algebraic, $z$ remains transcendental. Otherwise propagation again makes $z$ transcendental over the resulting field. Both $w,w'$ now belong to that field as regular coordinates of normalized log one. The two-contact calculation in Section 3 is impossible. This proves Theorem 2. $\square$

## 6. Cutting off the trees and summing the costs

**Proof of Theorem 1.** It suffices to take arbitrary sequences $\delta\to0$ and $N\to\infty$ under the stated hypotheses and to bound the resulting upper limits, by diagonal selection. We may pass to subsequences throughout. If $H/L$ stays bounded below by a positive constant then the first left side vanishes by [Strict, Theorem 1](Strict.md#1-a-gap-for-repeated-prime-factors), using the strict radical inequality there. The second vanishes as well. Indeed a repeated contribution with $\log q/H\to1$ would require $\log p\ge(1+\eta)\log q$ for some fixed $\eta>0$, contrary to $p\le P$. We can therefore assume $H=o(L)$.

Fix $C>1$ and a depth $h\ge1$. Take all the roots in $\mathcal R_{\delta,A}$ and follow their suppliers backwards for $h$ steps. Include a supplier $p$ exactly when $a_p$ is even and $W_p\le CH$. We always mean positive contributions $m_{pq}>0$.

For these fixed cutoffs the resulting paths form disjoint trees for all sufficiently late indices, each included contribution has multiplicity one, and every encountered prime $p$ has
$$
                            \log p=(1+o(1))H                       \tag{8}
$$
uniformly. We give details because the number of roots need not be bounded.

Any selected root satisfies (2) along a filter after fixing its exponent. Induct on depth. At the next step into a previously reached label of log size asymptotic to $H$, an included supplier cannot have exponent tending to infinity. Otherwise $Y=p^{a_p+1}$ has log size between $(1-o(1))H$ and $CH+o(H)$, and the reached label divides $Y-1$. Follow the already chosen fixed path forward to the root. Its exponents can be fixed by the induction hypothesis, and at most the root can have odd exponent. [Strict, Lemma 3](Strict.md#3-a-path-from-a-growing-exponent) gives a strict radical gain at the root, contradicting (2). The previous path is simple by induction. Thus the included exponents are uniformly bounded at the new step. Each new label has positive normalized log size after taking a filter, since its output is at least the previous label. Theorem 2 now gives (8) and simplicity on that path. Any failure of disjointness is witnessed by just two paths of length at most $h$. Applying Theorem 2 to those paths rules it out. This argument uses no simultaneous height estimate on a growing number of variables.

Let $V_j$ be the labels at depth $j$ and $n_j=|V_j|$, so $V_0=\mathcal R_{\delta,A}$. For $0\le j<h$ let $b_j$ count the copies at columns in $V_j$ from excluded rows, together with their positive deficits $\max(0,a_q-v_q(\sigma(N)))$. The disjointness of the columns, (8), and the bound $\sum_p(\log S_p-W_p)\le\log(1+L)$ give
$$
       (1-o(1))H\sum_{j<h} b_j
                 \le \sum_{p:W_p>CH}W_p+CH+\log(1+L)+\log D.        \tag{9}
$$
Here $CH$ allows the one odd-exponent supplier below the cutoff. In particular the omitted copies at different levels have not been counted twice.

The number of included copies at level $j$ is exactly $n_{j+1}$. At every positive level the exponents are even and at least two. Hence
$$
 \sum_{q\in V_0}a_q\le n_1+b_0,\qquad
                    2n_j\le n_{j+1}+b_j\quad (1\le j<h).
$$
Iterating gives
$$
      \sum_{q\in V_0}a_q
                \le 2^{1-h}n_h+\sum_{j=0}^{h-1}2^{-j} b_j .
$$
Multiply by $H/L$ and use $H n_h\le(1+o(1))L$ by (8). Taking upper limits in (9) and then sending $h\to\infty$ and $C\to\infty$ gives the first bound with $t$ in place of $\min(s,1/2)$. We next sharpen the accounting.

## 7. Three disjoint costs

First note that along any sequence with $a_p\to\infty$ we have
$$
        \log\big(S_p/\operatorname{rad}S_p\big)=o(W_p).
$$
At scale $W_p$, $Y=p^{a_p+1}$ is sparse. Replace its slot by $Y-1$ at the prime divisors of $Y-1$ to obtain the estimate for $Y-1$ by (F), which implies it for its divisor $S_p$. Since $j\le2(j-1)$ for $j\ge2$, all the repeated contributions from exponents above $A'$ together cost at most $\epsilon_{A'} L$ for some $\epsilon_{A'}\to0$. This is uniform by the same countersequence argument.

In (9), for any fixed $\eta>0$, every column counted has $\log q\ge(1-\eta)H$ eventually by (8). Rows with $W_p>CH$ have $a_p>C$. Thus the first sum on the right in (9) can be replaced by
$$
             \sum_{\substack{p,q:\ W_p>CH,\ \log q\ge(1-\eta)H\\m_{pq}=1}}
                     \log q+\epsilon_{\lfloor C\rfloor}L .
$$
Let $h$ and then $C$ grow, then send $\eta$ down to zero. This gives the bound by $s$ for $R_{\delta,A}/L$. For each fixed $A'$ all contributions to $M_\delta$ from $a_p\le A'$ come from $\mathcal R_{\delta',A'}$ for some $\delta'\to0$, by the observation following Theorem 2 and selection of a countersequence if necessary. They cost at most the weight of those roots plus $\log(1+L)$. Letting $A'$ grow gives the bound by $s$ for $M_\delta/L$.

We now give three disjoint lower bounds on the weight needed. Continue with $\delta\to0$, $H=o(L)$, and fix $A,A'$. Write $M^{(A')}_\delta$ for the part of $M_\delta$ from $a_p\le A'$. There is an upper bound $K=K(A')$ along this sequence on the number of these suppliers of a single target. Otherwise we could choose two such primes $p_1,p_2$ algebraically independent over $\mathbb Q$ in the sequence field. Indeed on a subsequence of growing sets, avoid the first $j$ nonzero bivariate rational polynomials simultaneously on the Cartesian square, increasing $j$ slowly. Repeated interpolation for their product suffices when the set exceeds the degrees in both variables. Include the difference to make the primes distinct. Fix the two exponents on the filter.

For each $p_i$ take the logarithmic frame slot $p_i$ unless the output $S_{p_i}$ gives a strictly positive local determinant gain at a prime dividing it, in which case take the output. Use Euler derivatives in the two independent variables over $\mathbb Q$. The determinant is diagonal in these choices. Each separate slot gains $\log S_{p_i}-O_{A'}(1)$ at the prime divisors of its output by the fixed resultant. Indeed retaining the original slot when necessary truncates the loss at the smaller of the valuations of $S_{p_i}$ and $p_i S'_{a_{p_i}}(p_i)$, which is bounded in total log weight by the resultant of $S_{a_{p_i}}$ and $X S'_{a_{p_i}}$. Bound its separate charge from above by $\log p_i+\log\operatorname{rad}S_{p_i}=\log S_{p_i}+o(H)$ by (2). The joint frame saves at least $\log q$ on the common target, contradicting (F). This argument uses independence over $\mathbb Q$, so moving small coefficients are not an obstacle. All these multiplicities are two eventually by the observation after Theorem 2.

For fixed $C>A$ split the available weight as follows.

* The roots $\mathcal R_{\delta,A}$ consume $R_{\delta,A}$.
* The rows with $W_p>CH$ are disjoint from these roots. By (9) and the tree count they consume at least $R_{\delta,A}-2^{1-h}L-o(L)$.
* The targets counted by $M^{(A')}_\delta$ with $W_q\le CH$ are outside both sets, after ignoring the one possible odd-exponent supplier. Indeed if $q$ were a root and $p$ an even-exponent supplier of bounded exponent, $p\to q$ would have multiplicity one by Theorem 2 on any offending sequence. The one ignored row costs at most $A'H+\log2=o(L)$. The targets omitted because $W_q>CH$ number at most $L/(CH)$, thus account for at most $2K L/C$ of $M^{(A')}_\delta$. The remaining targets therefore consume at least $M^{(A')}_\delta-2K L/C-o(L)$ of the weight of $N$. Here the difference between actual column input and available weight costs at most $\log(\sigma(N)D/N)=o(L)$ in total positive excess.

Add the three bounds. Send $h$ and $C$ to infinity for fixed $A,A'$, and then $A'$ to infinity. This proves the asserted joint bound, in particular the factor $1/2$ for the roots. Finally for fixed $A'$ we have
$$
      M_\delta\le R_{\delta',A'}+\epsilon_{A'}L+o(L),
                   \qquad \delta'\to0,\quad\delta'\ge\delta .
$$
Use the joint bound at $\delta'$ with root cutoff $A'$, and $M_{\delta'}\ge M_\delta$. Let $A'$ grow to obtain the factor $1/3$ in (1). This proves Theorem 1. $\square$

## 8. A refinement using the interior levels

Fix $C_0>1$, $h_0\ge1$ and $0<\eta<1$. Let $B_j$ denote the sum of $W_p$ at depth $j$ of the construction in Section 6 with cutoff $C_0$ and the same roots $\mathcal R_{\delta,A}$. Count each label once at a given depth. Let $U_{\delta,A,\eta}$ be the sum of $m_{pq}\log q$ over the **union** of the pairs counted in $M_\delta$ and the pairs with $p\in\mathcal R_{\delta,A}$ and $q\ge P^\eta$.

**Corollary 4.** Under the same hypotheses,
$$
   \lim_{\delta\downarrow0}\limsup_N
   \frac{2 R_{\delta,A}+\frac32\sum_{j=1}^{h_0} B_j+
                     U_{\delta,A,\eta}}{L}\le1.                    \tag{10}
$$
Thus, for example, if all but $o(L)$ of the output weight of the specified roots lands at primes at least $P^\eta$, the root weight itself is bounded by $(1/3+o(1))L$ in these limits.

**Proof.** Work again on any diagonal sequence, with $H=o(L)$ since the other case has no roots eventually and no counted contributions. Take $h=h_0+1$ and $C>\max(C_0,A)$ for the tree construction, and denote the weights for this larger cutoff by $B'_j$. Thus $B'_j\ge B_j$ for $1\le j\le h_0$. The levels up to $h$ are disjoint and avoid $W_p>CH$. By (8) and the column inequalities,
$$
 H\sum_{j<h}b_j
     \ge \sum_{j<h}B'_j-H\sum_{j=1}^h n_j
     \ge R_{\delta,A}+\tfrac12\sum_{j=1}^{h-1}B'_j
                                 -\tfrac12 B'_h-o(L).
$$
Indeed $Hn_j\le(1+o(1))B'_j/2$ at positive levels. By (9) the same lower bound holds for the total weight of the rows with $W_p>CH$.

To count targets in the union, truncate the suppliers in $M_\delta$ at exponent $A'\ge A$. All remaining suppliers are roots in the limiting sense of (2), since either they are in the specified set or they supply a repeated copy at the top. The interpolation argument of Section 7 still bounds their number per target. It now saves at least $\eta H$ on the common target, and all multiplicities are bounded by $(A'+1)/\eta$ for large $H$. Targets with $W_q>CH$ therefore account for only $O_{A',\eta}(L/C)$ along the sequence, with the bound on suppliers fixed independently of $C$. After discarding the one possible odd-exponent supplier, none of the other targets belong to **any** of the levels through $h$. Otherwise appending the bounded even-exponent supplier to that path puts a root at positive depth, contradicting (3). This test allows the one additional step regardless of cutoff.

Adding the costs of all levels, the large rows, and these remaining targets gives (10) on sending $C$ and then $A'$ to infinity. The last level has a nonnegative coefficient $1/2$ and can be dropped. $\square$

## 9. Checks and limitations

The [finite script](source/Predecessors-source/verify.mjs) checks the local derivative comparison at 1,228 prime incidences with 11 trial derivative valuations per incidence. It tests 641 common geometric-sum factors, 1,235,304 choices of tree level counts and 40,896 instances of the final three-cost inequality with errors. These tests cover finite algebra and accounting. They cannot establish (F), the curve argument or the limiting statements.

There is an instructive finite failure if one drops the scale assumptions. We have $S_4(3)=11^2$. Both $7$ and $13$ supply $3$ with exponent two, while $S_2(107)$ is divisible by both $7$ and $13$. The two backwards branches meet at $107$. Theorem 2 does not prohibit this finite pattern.

The log of a prime factor may be much smaller than $H$, and the sum of the log weights at such primes might account for nearly all of $L$. Even in the upper range, single contributions from many different suppliers can still fill a column. A bound on repeated contributions does not preclude that outcome. No contradiction for arbitrary odd perfect numbers or restricted odd harmonic numbers is claimed. This draft has not been formally verified or peer reviewed.
