# Eleven integer triples controlling a large prime factor

**Jacob Sussman** · AI-assisted proof draft for review

[The quadratic equation argument](QuadraticCut.md) uses ordinary integer $abc$ to give $P\le N^{4/13+o(1)}$ for the largest prime $P$ of an odd perfect number. Here is a finite version. The first inequality below uses no conjecture. It bounds $P$ by $N$ and a quantity measured on at most eleven explicit integer triples. The second inequality explains exactly how a proposed input from the anonymous release would apply. The arguments are mathematical drafts for independent review.

## 1. A finite alternative

Write $\operatorname{rad}(n)$ for the product of distinct prime divisors of $n$. For positive coprime integers $A+B=C$ define
$$
                    d(A,B,C)=\max(0,\log(C/\operatorname{rad}(ABC))).
$$
For a signed three-term relation with nonzero terms summing to zero, move terms to give a positive sum and divide by the common gcd first.

Let $N$ be odd perfect, $q=P$, $L=\log N$ and $Q=\log q$. We specify a list $\mathcal T$ below. Let $d_*$ be the maximum of $d$ over this list, or zero for an empty list.

**Theorem 1 (unconditional).** With at most eleven triples,
$$
               \boxed{\displaystyle 13Q\le4L+32(10+d_*).}       \tag{1}
$$
Thus if $13Q-4L>320$, one of these particular triples satisfies
$$
             \frac{C}{\operatorname{rad}(ABC)}
                 \ge e^{-10}\left(\frac{q^{13}}{N^4}\right)^{1/32}.
$$
The estimate is useful only when the prime is very large. It does not exclude candidates with small $P$.

**The list.** If $q^2\mid N$, take the empty list. Otherwise use [QuadraticCut, Section 1](QuadraticCut.md#1-exact-identities), in particular
$$
 N=qp^aX,\quad S_a(p)=mq,\quad k=v_p(q+1),\quad
 2p^k X=mW(q+1),\quad \sigma(X)=p^{a-k}W,\quad X=s^2,
$$
where $p^a$ is the unique supplier of $q$, $S_b(x)=1+x+\cdots+x^b$, and $W=\gcd(X,\sigma(X))$. Use first
$$
         p^{a+1-k}+\frac{(p-1)m-1}{p^k}=(p-1)\frac{m(q+1)}{p^k}.       \tag{2}
$$
If $a\ge6$ stop here. For $a=2,4$ list the exact components $x^b$ of $X$ for which $S_b(x)=p^{e_x}w_x$, $e_x\ge1$, $p\nmid w_x$. Call these bases suppliers. Let $U$ be the product of all other components of $X$, so $W=\sigma(U)\prod_x w_x$. Put $A_x=(x-1)w_x$ and $n_x=b+1$. Add
$$
  1+A_xp^{e_x}=x^{n_x}\quad\text{for every supplier},                   \tag{3}
$$
and, for each unordered pair of suppliers with $e_x=e_y=1$, add the normalized relation
$$
           A_y x^{n_x}-A_x y^{n_y}=A_y-A_x .                            \tag{4}
$$
The difference cannot vanish since powers of distinct primes are distinct. There are at most four suppliers by $\sum_x e_x=a-k$, so the count is at most $1+4+6=11$.

## 2. A smaller logarithmic scale

Set $E=10+d_*$. Suppose $13Q>4L+32E$. The exponent of $q$ is one, since otherwise $q^4<2N$. Write $H=\log p$, $M=\log m$ and
$$
 r=2M+\log W-kH\le L-3Q+\log3<Q/4-8E+\log3,                      \tag{5}
$$
where the first inequality uses [QuadraticCut, (4)](QuadraticCut.md). Also $p^k<2m$ implies $r\ge kH-2\log2$. In particular $Q>32E-4\log12$.

In the primitive triple (2), $\operatorname{rad}(m(q+1)/p^k)\le2s$. Bounding the other three radical factors by $p$, $((p-1)m-1)/p^k$ and $p-1$ gives
$$
 (a+1-k)H\le (3-k)H+M+\log(2s)+d_*.
$$
Since $X\le(3/2)p^{a-k}W$ by the exact identities and $q>p$, we obtain
$$
                      (a-4)H\le r+2d_*+\log6 .                  \tag{6}
$$
For $a\ge6$ the left side is at least $(Q-\log2)/3$ since $Q\le aH+\log2$. This contradicts (5). Hence $a=2$ or $4$, and $H>7E$ by the lower bound for $Q$. Also $k\ge1$ would give $r\ge H-2\log2$ against (5). Thus $k=0$.

The change of scale allows the finite inequalities to have exactly the constants of the limiting proof. Set $B=H-E$ and
$$
 \lambda_x=\frac{\log x}{B},\quad
 v_x=\frac{\log w_x+e_xE-\log I(x^b)}B,\quad
 u=\frac{\log U+E}B,\quad
 \mu=\frac MB,\quad h=u+\sum_x v_x,\quad \Delta=2\mu+h ,
$$
where $I(t)=\sigma(t)/t$. These are finite quantities. As $1<I(x^b)<3/2$, each $Bv_x$ exceeds $\log w_x$ by more than 9. We have
$$
 b\lambda_x=e_x+v_x,\qquad
 B\Delta\le r+(a+1)E< aB/4.                                   \tag{7}
$$
Indeed the first identity uses $S_b(x)=x^b I(x^b)$. For the second use $\sum e_x=a$, $U\le\sigma(U)$, (5) and $Q\le aH+\log2$. In particular $h<1$.

## 3. Checking every input to the finite case split

We verify the inequalities of [QuadraticCut, Sections 5–8](QuadraticCut.md#5-suppliers-of-p) with (7). The smaller scale absorbs the errors explicitly.

**Single contributions.** By (3), $A_xp^{e_x}<x^{n_x}\le x A_xp\exp(d_*)$. Thus $(e_x-1)H\le\log x+d_*$, giving $e_x-1\le\lambda_x$ for $e_x\ge2$ and trivially for $e_x=1$. This proves (10) of that paper. In particular a repeated contribution has $e_x=2$, $b=2$.

**Pairs.** In (4) put $g=\gcd(A_yx^{n_x},A_xy^{n_y})$. The largest normalized term is at least $A_xA_y p/g$ and the radical is at most $xy A_xA_y|A_y-A_x|/g$. This gives $B\le\log x+\log y+\log|A_y-A_x|$, proving (11) there.

**Abundancy.** For any subset $J$ of the suppliers put $T=\min(\{p\}\cup\{x:x\notin J\})$, taking the latter set only among suppliers. Approximate $I(N)$ by $I(U)\prod_{x\in J}x/(x-1)$. There are at most six factors other than $I(U)$ including $p,q$. Each old or new factor is at most $3/2$ and the change in each is at most $2/T$, using $x^{n_x}>p$ for retained factors. Telescoping and $I(U)<2$ bound the error by $200/T$. Parity gives a lower bound $1/(U\prod_{x\in J}(x-1))$. Since $E>\log 200$, this gives (12) there with $u$ as defined above.

**Feedback.** Every supplier divides $q+1$. Indeed $M+\log W\le r<B$ by (5) and $a\le4$, whereas $b\log x=(e_x+v_x)B>B$. Now use $2X=mW(q+1)$. For $e_x=1$, the positive integer in (13) there is at most $6mw_x^a$. This gives $\lambda_x\le\mu+a v_x$.

**Order tests.** In Section 6, $p>7$ and $b\log x<2B$ for every single contribution. Thus for $b=4,6$ the products and powers used to distinguish roots are strictly below $p$. Two quadratic bases with the same $e$ are below $\exp(eB)$, so their sum plus one is less than $p^e$. For a quadratic double supplier $z$ and a quadratic single supplier $y$, $z\ge p$ by $S_2(p-1)<p^2$, and $y<\exp B<p$. In $2z+1=2cp\pm(2y+1)$ we have $0<c\le3z/p$. Thus
$$
 w_y+c(2y+1)<\exp B+9zy/p\le\exp B+9\exp(2B)/p<p
$$
because $\lambda_z+\lambda_y=(3+v_z+v_y)/2<2$. Also $w_y<y$ since $v_y<\lambda_y$. This proves the same exclusion as in Section 6.

**The last two congruences.** For the double supplier in Section 7, the positive integer $[1+w+(1+m)w^2]^2-w(1+w)^2$ is at most $16m^2w^4$. The excess of $Bv_z$ over $\log w$ absorbs $\log16$, giving $\lambda_z\le4v_z+2\mu$.

In Section 8, $Bu\ge\log\sigma(U)$, $Bv_j\ge\log w_j$ and $B\mu=\log m$, enough for each divisibility comparison excluding $y\mid mW$. The positive multiple of $y$ obtained from $y^2\mid q+1$ is at most $6mw_y^4/y+10w_y^3$. Since $Bv_y-\log w_y>9$, this gives $\lambda_y\le\max(\mu+4v_y-\lambda_y,3v_y)$ exactly.

**Conclusion.** For $a=2$ the inequalities in (12) and (13) there give $1\le2\Delta$ after ruling out a lone repeated supplier by (12). For $a=4$ a double contribution gives $\Delta\ge3/4+(2-4\mu)/7+2\mu>1$ by Section 7. With four single contributions the argument of Section 8 from (10)–(13) there gives $u+\sum_{\rm retained}v_i+\mu/4\ge4/5$. The discarded contribution has $v\ge1/3$ in the absence of a quadratic supplier. Otherwise it must have $v+7\mu/4<1/5$, in contradiction to the last congruence estimate with $\lambda_y=(1+v)/2$. These are the same rational inequalities with $\Delta<a/4$ in place of $\Delta<(a-\mu)/4$. This proves (1). $\square$

## 4. The precise input from the release

Fix $\epsilon>0$ and $K\ge1$. Suppose the inequality
$$
               C\le K\operatorname{rad}(ABC)^{1+\epsilon}
$$
holds on the list alone. Every largest term $C$ is at most $N^{3/2}$. For (2) use $(p^{a+1}-1)(1+1/q)\le2N\le N^{3/2}$, since $q>p$. For (3) use $x^{b+1}\le(x^b)^{3/2}$. Each product term in (4) is at most $x^{n_x}y^{n_y}\le X^{3/2}$ and normalization cannot increase the maximum. Therefore $\operatorname{rad}(ABC)\le C^3\le N^{9/2}$, so (1) implies
$$
                    \boxed{q^{13}\le e^{320}K^{32}N^{4+144\epsilon}.}     \tag{8}
$$
For example $\epsilon=1/2048$ gives exponent $521/1664$ on $N$ for the bound on $q$ itself. The multiplicative constant may be enormous.

At revision [9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) the release defines [NatAt](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Foundations/Statement.lean#L10-L17) using the product of distinct natural prime factors, positive summands and coprimality. The normalized list meets exactly these conditions. The [tower definition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Statement/Explicit.lean#L8-L14) and the [declaration abcQTower](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Effective/Main.lean#L31) would give (8) for every integer $n\ge0$ with
$$
 \epsilon=1/(n+1),\qquad K=T_{10}(2^{15}(n+2)),\qquad
 T_0(x)=x,\quad T_{r+1}(x)=2^{T_r(x)}.
$$
We have inspected the definitions and theorem statement. We have **not** verified the development or its dependencies. This specialization is conditional. Taking $n$ large and then $N$ large recovers the $4/13+o(1)$ exponent. An integer estimate suffices here without a representation of the whole prime graph.

## 5. Limits and reproducibility

The [checker](source/Eleven-source/verify.mjs) exercises primitive normalization, exact radical comparisons, synthetic supplier pairs, counts and the changes of numerical constants. Run with Node using `node verify.mjs`. The run covered 45 instances of (2), 146 of (3), and 211 pairs in (4). The local data need not extend to any perfect number. The checks neither verify the general proof nor certify the release. This note gives no lower bound requiring $q$ to be in the range where (1) is restrictive.
