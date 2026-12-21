# Largest primes in the square criterion and repeated cancellation

Proof notes · 20 December 2026 · For independent review

This is an extension to *Harmonic-prime-bounds.pdf*. The paper remains unchanged. There is a short version of the application in §1. The proof in §§2–7 is self-contained apart from the stated abc input. The auxiliary calculations and remaining checks are in §8. Section 9 gives a direct bound for a hypothetical failure of the cubic inequality.

## 1. Statements and relation to the denominator problem

Write $\sigma$ for the divisor sum, $\tau$ for the divisor count, $D(m)=m/\gcd(m,\sigma(m))$, $U(m)=\sigma(m)/\gcd(m,\sigma(m))$, and $H(m)=m\tau(m)/\sigma(m)$. If $m$ is an odd square and $x>1$ is odd, define a reduced fraction
$$
\frac{U}{D}=\frac{(x+1)\sigma(m)}{xm},\qquad (U,D)=1.
$$
These unadorned letters refer to this fraction throughout the proof. There is no assumption that $x$ is prime or coprime to $m$. Write $P^+(j)$ for the largest prime divisor of $j>1$. The prime estimates use the positive rational abc inequality in the following precise form, for coprime positive $a+b=c$,
$$
 c^{1-\delta}\ll_\delta\operatorname{rad}(abc).
$$
The two fixed values below are respectively the usual exponents $1.01$ and $1.001$. The constants are unevaluated. We do not need uniformity as $\delta$ tends to zero.

**Proposed transfer theorem.** Let $P$ be any prime dividing $mx$, with $P>U$. Unconditionally $P^3\ll mxU^2$. The following estimates additionally use abc.

| Hypothesis | Proposed bound |
|---|---|
| $\delta=1/101$, arbitrary odd $x$ | $P^{19/6}\ll mxU^2$ |
| $\delta=1/101$, $x$ prime | $P^{51/16}\ll mxU^2$ |
| $\delta=1/1001$, $x$ prime | $P^{16/5}\ll mxU^2$ |

The last two rows only need separate work for $P=x$. In fact for every prime $P\mid m$ we have $P^4<Umx$ without abc, even if $P\le U$.

**Odd perfect application.** For a hypothetical odd perfect number $N$, exactly one prime exponent is odd. If the largest prime $P$ has exponent at least two, $P^4<2N$ follows from $P^a\mid\sigma(N/P^a)$ for $P^a\parallel N$. Otherwise $m=N/P$ is square and $x=P$ gives $U=2,D=1$. Thus
$$
 P^+(N)\ll N^{16/51}\quad(\delta=1/101),\qquad
 \boxed{P^+(N)\ll N^{5/16}}\quad(\delta=1/1001).
$$
The first can be compared directly with the paper's $303/952$ at the same abc exponent. The second is a fixed exponent with no $\varepsilon$ loss. The original limiting exponent in the paper was $6/19+\varepsilon$.

**Odd harmonic application.** A formal solution has integral $K=2xH(m)/(x+1)$, equivalently $U\mid 2\tau(m)$, since $K=2\tau(m)D/U$. If $H(m)=A_0/B_0$ in lowest terms, the exact test is $d_x=(x+1)/2\mid A_0$ and $B_0\mid x$, by coprimality. The correspondence with odd harmonic numbers with $v_2(\tau(n))=1$ additionally requires $x=q^{v_q(m)+1}$ for a prime $q$. Indeed doubling the number of terms in the geometric sum at $q$ gives $\sigma(mx)=(1+x)\sigma(m)$ and $\tau(mx)=2\tau(m)$. Conversely replace the unique odd exponent $e\equiv1\bmod4$ by $(e-1)/2$ to recover $m$.

For every formal solution, including the two composite examples from the search, $P^+(mx)\ll_\varepsilon (mx)^{6/19+\varepsilon}$ under the first abc input. The case $P\le U$ is harmless since $U\le2\tau(m)\ll_\varepsilon m^\varepsilon$. For **matched** solutions, either $x$ is prime or every prime of $mx$ already divides $m$. The exponents therefore improve to $16/51+\varepsilon$ and $5/16+\varepsilon$ under the two respective inputs. The elementary divisor estimate follows by bounding $a+1\le p^{a\varepsilon}$ for $p\ge2^{1/\varepsilon}$ and taking the finite product of suprema for smaller primes.

**Repeated shared factors.** Put $g=\gcd(m,\sigma(m))$, $t_m=\tau(m)$ and $R=\operatorname{rad}(m)$. For every formal solution
$$
 \frac{x}{2t_m}<D(m)\le t_m x,\qquad D(m)\mid Kd_x.
$$
Indeed $A_0\mid t_mD(m)$ and $U(m)\mid t_m x$. The last assertion follows from $\sigma(m)/m=t_m x/(Kd_x)$. Thus each prime factor of $m\sigma(m)$ either divides $mx$ or divides $t_m$. The estimates above apply to $P^+(m\sigma(m))$ with $mx$ replaced by $mD(m)$ and an arbitrarily small exponent loss.

For $x=q$ external and matched, $x^{11/5}\ll m U^2$ under the second input when $q>U$, and $x\le U$ suffices otherwise. When $h=v_q(m)\ge2$, we have $q^{2h+1}\parallel n=mx$ and $Un>q^{4h+2}$ by the component argument. Hence $x\le(mU)^{3/7}$ without abc. Consequently every matched solution satisfies under the second input
$$
 D(m)\ll_\varepsilon m^{5/11+\varepsilon},\qquad
 \boxed{\frac{g}{\operatorname{rad}(g)}\gg_\varepsilon m^{1/22-\varepsilon}}.
$$
Indeed $g=m/D(m)$ and $\operatorname{rad}(g)\le R\le\sqrt m$. In the internal case the exponent on the repeated part is $1/14-\varepsilon$ unconditionally. In the perfect subcase $D(m)=d_x$ and $U=2$, so the estimates with $5/11$ and $1/22$ need **no loss**. The $1/22$ bound forces repeated copies in the shared part, without asserting that any one prime must be large.

**A test for arbitrary squares.** If $P\mid U(m)$ is prime, set $x=P$. Then
$$
 U=\frac{U(m)}P\frac{P+1}{\gcd(P+1,D(m))},\qquad
 \frac{U(m)}P\frac{P+1}{\gcd(P+1,D(m))}
 \gg \frac{P^{11/10}}{\sqrt m}\quad(\delta=1/1001).
$$
The formula follows by reduction. If $P\le U$, the estimate is automatic from $P\le\sigma(m)\le m^2$. This describes the cost of cancelling factors of $P+1$ in a general square, without a harmonicity assumption. An odd deficient-perfect $m$ gives the formal solution $x=U(m)=2D(m)-1$ including when this integer is composite, so the unrestricted multiplier estimate applies directly.

**Limit of this approach.** For an odd perfect number the corresponding square is deficient and has odd divisor sum. The cubic conjecture would force $D(m)\ge (m/R)^{1/3}/10^{16/3}$, at least $m^{1/6}/10^{16/3}$. The upper bound $D(m)\ll m^{5/11}$ is compatible with this. None of the estimates proves the cubic bound, rules out all matched solutions, or proves a reverse implication to Ore's conjecture.

## 2. Removing one prime of a possibly composite multiplier

Fix a prime $P\mid mx$. If $P^j\parallel m$, then
$P^j\mid D(x+1)\sigma(m/P^j)$, since $P\nmid\sigma(P^j)$. Thus $Umx>P^{2j}\ge P^4$. From now on $P\mid x$, $P\nmid m$ and $P>U>D$. Write
$$
 x=zP,\quad p^a\parallel m,\quad \sigma(p^a)=dP,\quad A=m/p^a .
$$
Such a $p$ exists since $P\mid\sigma(m)$. We need neither uniqueness nor that $P$ be largest. The exponent $a$ is even and $A$ is square. We have
$$
 U z p^a A=Dd(zP+1)\sigma(A),\qquad p^a<dP<3p^a/2.
$$
In particular $z\mid Dd\sigma(A)$, whence $z\le U d A$ since $D\sigma(A)<UA$. Put $t=v_p(zP+1)$. If $t>a$, then $p^{a+1}\mid(p-1)d-z$ by $(p-1)dP=p^{a+1}-1$. As $(p-1)d<p^{a+1}$ and $z$ is odd, this forces $z\ge p^{a+1}$. Now $mxU^2/P^3=p^a A z U^2/P^2\gg U z^2/P\gg P$, more than needed.

Suppose $t\le a$ and put
$$
 b=a-t,\qquad e=D\sigma(A)/p^b,\qquad Y=U z e d^2/p^t .
$$
The displayed balance proves $e$ integral since $p\nmid d$. Also
$$
 UzA=e d(zP+1)/p^t,\qquad z\mid ed,\qquad
 \frac{mxU^2}{P^3}=Y\frac{p^a}{dP}\frac{zP+1}{zP}\asymp Y. \tag{1}
$$
The divisibility by $z$ follows by multiplying through by $p^t$. We seek $Y\gg p^{a\theta}$ for $\theta=1/6$ in general, and $3/16$ or $1/5$ when $z=1$, unless we have already obtained $Y\gg P^\theta$.

For $t=0$, $Y\ge U$. If $t\ge1$ and $z\le(p-1)/2$, then $d\equiv-z(1+p+\cdots+p^{t-1})\pmod{p^t}$ yields $d\ge p^t/2$ and $Y\ge Up^t/4$. If $z>(p-1)/2$, the nonzero multiple $(p-1)d-z$ of $p^t$ has one of two signs. For negative sign $p^t\le z$ and $Y\ge Uz d$ by $ed\ge z$. For positive sign $p^t\le pd$ and $Y\ge U z^2/p\ge Up/4$. This proves $Y\gg U$ unconditionally, and handles $a=2,4$ whenever $t\ge1$.

## 3. The abc step and large exponents

Let $Q=\sqrt A/\operatorname{rad}(A)$. Define
$$
 u=zp^{b+1},\qquad v=((p-1)d-z)/p^t,\qquad w=(p-1)d(zP+1)/p^t.
$$
These integers satisfy $u+v=w$, $p\nmid w$, and $ew=(p-1)UzA$. In particular $g_0=\gcd(u,w)$ divides $z$ and $v$. If $v<0$ use $w+|v|=u$ before dividing through by $g_0$. The radical of the primitive triple is at most
$$
 p(z/g_0)(|v|/g_0)(p-1)U\operatorname{rad}(A).
$$
Indeed $w/g_0\mid(p-1)U(z/g_0)A$ and $u/g_0=(z/g_0)p^{b+1}$. Applying abc with larger term at least $u/g_0$, then cancelling $z/g_0$, yields
$$
 p^{(b+1)(1-\delta)}\ll z^\delta p^2 |v|U\sqrt A/Q .
$$
Using $A\asymp e p^b/U$ and $|v|\le p^{1-t}d\max(1,z/(pd))$ gives
$$
 \boxed{p^{a-4-2\delta(b+1)}Q^2\ll z^{2\delta-1}\max(1,z/(pd))^2 Y.} \tag{2}
$$
For $z\le pd$, $a\ge6$ this suffices since $a-4-2\delta(a+1)\ge a/5$. If $z>pd$, then $p^t\le z$ and $Y\ge z$ by (1), including $t=0$. Hence $p^{a-2-2\delta(a+1)}\ll Y^{2+2\delta}$, sufficient for $a\ge4$. For $a=2$, $z>pd$ already gives $Y\ge p$.

It remains to treat $a=2,4$ with $t=0$. If $p\mid UDz$ then $Y\ge p$, and if $x<p$ then $d>p^{a-1}$, both sufficient. Assume $p\nmid UDz$ and $x\ge p$. Now $v_p(\sigma(A))=a$.

## 4. Supplier identities and two small congruences

For the components $r_i^{v_i}\parallel A$ contributing to $p$, put $\sigma(r_i^{v_i})=m_i p^{k_i}$ with $k_i\ge1$ and $p\nmid m_i$. The other components multiply to $B$. Put $C=UD\sigma(B)$ and $M=\prod_i m_i$. Then
$$
 \sum_i k_i=a,\quad Ue=CM,\quad Y=CM z d^2,\quad
 r_i^{v_i}\asymp m_i p^{k_i},\qquad
 Uz A=eF(p),\quad F(X)=z(1+X+\cdots+X^a)+d. \tag{3}
$$
The rational gap between $U/D$ and $I(B)=\sigma(B)/B$ is at least $1/(DB)$, and at most $(U/D)(1/x+1/p+\sum_i 1/r_i)$ by multiplying the omitted reciprocal factors. Since $x\ge p$ and there are at most four suppliers, either $p\le6UB$, already sufficient, or
$$
 r_{\min}\le6UB\le6C. \tag{4}
$$

Abbreviate one supplier by $(r,v,h,k)$ where $h=m_i$. Define $R_k(T)=\operatorname{Res}_X(TX^k-1,F(X))$. By the integer Sylvester determinant identity, evaluation at $X=p$ gives
$$
 r^v\mid(e/h) R_k((1-r)h). \tag{5}
$$
Indeed $(1-r)hp^k=1-r^{v+1}$, $r^v\mid eF(p)$ and $r\nmid h$. For $|T|\ge1$ the resultant is nonzero and $|R_k(T)|\ll |T|^a(z+d)^k$. A root of the first polynomial has modulus at most one. At a root of $F$, $X^{a+1}=1+(d/z)(1-X)$ precludes that disk except possibly $X=1$, where $F(1)>0$. Use the product over the $k$ roots to get the bound.

**Case $a=2$.** Choose $r=r_{\min}$. If $v=2$ then $Y\ge C\gg\sqrt p$. If $v\ge4$, (5) and (3) give $p^k\ll e r^2(z+d)^k$ and $r^5\ll Ue p^k$ by (4). Raising the first to the fifth power gives $p^{3k}\ll (Ue)^7(z+d)^{5k}$. Since $z+d\le2zd$, this gives $p^3\ll Y^7$. Both alternatives exceed the required $p^{2/5}$ lower bound on $Y$.

**The positive coefficient calculation for $a=4$.** Write $L=z+d$, $A_2=L^2-d^2$, $A_3=L^3-d^3$, $A_4=L^4-d^4$. Direct expansion gives the coefficients of $R_k$, in descending powers $T^4$ through $1$.

| $k$ | $T^4$ | $T^3$ | $T^2$ | $T$ | $1$ |
|---|---|---|---|---|---|
| 1 | $L$ | $z$ | $z$ | $z$ | $z$ |
| 2 | $L^2$ | $A_2$ | $A_2$ | $z^2$ | $z^2$ |
| 3 | $L^3$ | $A_3$ | $z^3$ | $z^3$ | $z^3$ |
| 4 | $L^4$ | $A_4$ | $z^2(6d^2+4dz+z^2)$ | $z^3(4d+z)$ | $z^4$ |

These identities can also be obtained by reducing $F(X)$ modulo $X^k-1/T$ and multiplying its values at all the roots, then multiplying by $T^4$. In particular $W_k(T)=4R_k(T)-T R_k'(T)$ has positive coefficients through degree three and degree at most $k-1$ in $d$.

If $r\mid R_k((1-r)h)$, then $r\mid R_k(h)$, so
$$
 r\ll h^4 L^k. \tag{6}
$$
If $r^2\mid R_k((1-r)h)$, the first-order expansion gives
$$
 r\mid R_k(h)/r+W_k(h).
$$
The integer on the right is **positive**. Thus either $r^2\le2R_k(h)$ or $r\le2W_k(h)$. For a square supplier $v=2$ with $r\nmid e$, substituting $r^2\asymp h p^k$ yields
$$
 h L^{2k/5}\gg p^{k/5}. \tag{7}
$$
Indeed in the first alternative $h^3 L^k\gg p^k$, and in the second $h^{5/2} L^k\gg p^{k/2}$. When $z=1$, the second alternative uses only $d^{k-1}$, so for $k\le3$ the stronger estimate is
$$
 h d^{4k/15}\gg p^{k/5}. \tag{8}
$$
Here $2(k-1)/5\le4k/15$ for $k\le3$. The first alternative alone costs at most $d^{k/5}$ after taking fifth roots and enlarging $h^{3/5}$ to $h$.

**A third digit when $k=1$.** If $r^3\mid R_1((1-r)h)$, then
$$
 \boxed{r\le20 L h^2.} \tag{9}
$$
Multiply the congruence by $1+4r+10r^2$, the inverse of $(1-r)^4$ modulo $r^3$. Put $T_1=h^3+2h^2+3h+4$ and $T_2=h^3+3h^2+6h+10$. This gives
$R_1(h)+r zT_1+r^2 zT_2\equiv0\bmod r^3$.
Hence $j=R_1(h)/r$ and $\ell=(j+zT_1)/r$ are positive integers, and
$$
 r\mid\ell-j+z(h^2+3h+6)
$$
by subtracting $j+zT_1$ from $\ell+zT_2$. If $r>20 L h^2$, then $j<h^2/4$ and $\ell<h^2$, so this last integer lies strictly between zero and $r$. This proves (9).

## 5. Fourth powers and square suppliers

For $a=4$, after §§2–3 we have $t=0,\ z\le pd$ and
$$
 Y\gg z^{1-2\delta}p^{-10\delta}Q^2. \tag{10}
$$
Each supplier with $v_i\ge4$ contributes $r_i^{v_i-2}\gg p^{k_i(1-2/v_i)}$ to $Q^2$. If their $k_i$ sum to at least two, $Q^2\gg p$, sufficient in all three rows. The remaining cases have either all square suppliers, or one higher supplier $r^v$ with $k=1$, $h=\sigma(r^v)/p$, and all others square. Let $S$ index the squares and put $J=\sum_{i\in S} k_i$, equal to four or three respectively. In the latter case
$$
 Q^2\ge r^{v-2},\qquad r^v\asymp hp,\qquad C\gg\min(r,\sqrt p).
$$
The last inequality follows by (3)–(4). If $r>\sqrt p$, then $h\gg p$ for $v\ge4$, already sufficient, so we can use $C\gg r$ whenever the unique higher supplier still needs to be considered. With all squares $C\gg\sqrt p$.

**A square base dividing $e$.** If $s=r_i$ for $i\in S$ divides $e$, first dispose of $s^2\mid e$, $k_i\ge2$ or two distinct such bases dividing $e$. Each gives $e\gg p$. Otherwise there is exactly one such $s$, its valuation in $e$ is one, and $k_i=1$. By (5) the first modulus (6) still applies. Thus
$$
 s\gg (m_i p)^{1/2},\qquad s\ll m_i^4 L,\qquad m_i L^{2/7}\gg p^{1/7}.
$$
If $s\mid M$, then $M\ge s m_i$ since $s\nmid m_i$. Consequently
$$
 Y\gg C p^{1/2}m_i^{3/2} z d^2\gg C p^{5/7}.
$$
If $s\nmid M$ then $C\ge s\gg\sqrt p$. The remaining square suppliers have total $k_i$ at least two. By (7), taking powers at most one and using $L\le2zd^2$, we have $M z d^2\gg p^{2/5}$, so $Y\gg p^{9/10}$. This separation ensures that a factor paid for by $M$ need not also be paid for by $C$.

**No square base dividing $e$.** From (7), multiplying and raising to $5/(2J)\le1$ gives $M z d^2\gg p^{1/2}$. With all squares this suffices. With one higher supplier the same calculation omitting its cofactor gives
$$
 Y\gg r h\, p^{1/2}. \tag{11}
$$
If $z=1$, the three units of square valuation obey (8), giving the sharper estimate
$$
 Y\gg r h\,d^{6/5}p^{3/5}. \tag{12}
$$
In the general case $J=3$ we will also use $Y\gg r h p^{1/2}d$ from (7), since $zd^2\ge Ld/2$.

## 6. The unrestricted multiplier, at abc exponent 1.01

We need $Y\gg p^{2/3}$. The case of a square base dividing $e$ is already settled. With a unique higher supplier, if $v\ge10$, then $4/5-10/101>2/3$ and (10) suffices. If $v\le6$, then $r\gg p^{1/6}$ and (11) suffices.

Suppose $v=8$. If $h\ge r^{1/4}$, then $p\ll r^{31/4}$, so (10) gives the exponent $24/31-10/101>2/3$. If $z\ge r^{1/4}$ it gives at least $3/4+(1-2/101)/32-10/101>2/3$. We may assume $h,z<r^{1/4}$. If $r^6\mid e$, we have $Y\ge r^6\gg p^{3/4}$. Otherwise (5) gives the third modulus in (9), so $z+d\gg r^{1/2}$. Thus $d\gg r^{1/2}$ for large $r$, with bounded $r$ harmless as $p\ll r^8$. The strengthened form of (11) gives $Y\gg p^{1/2}r^{3/2}\gg p^{11/16}$, sufficient. This proves the first conditional row.

## 7. A prime multiplier

Here $z=1$. The goals for $a=4$ are $Y\gg p^{3/4}$ at $\delta=1/101$ and $Y\gg p^{4/5}$ at $\delta=1/1001$.

In the first case $v\ge14$ is covered by $6/7-10/101>3/4$. In the second, $v\ge12$ is covered by $5/6-10/1001>4/5$. These use (10). When $s\mid e$ for a square supplier, §5 suffices in the ranges still to consider because $5/7+1/12>3/4$ and $5/7+1/10>4/5$. The all-square case is also settled.

We are left with one higher supplier and (12). Write $\nu=v_r(e)$. Since $r\nmid h$, $e\ge r^\nu h$. We can use the following two facts directly from (5), (6) and (9).
$$
 \nu<v\ \Longrightarrow\ r\ll h^4d,\qquad
 \nu\le v-3\ \Longrightarrow\ r\ll h^2d . \tag{13}
$$

**Cases $v=4,6,8$.** We prove the stronger $4/5$ with (12), regardless of the abc input. It suffices to prove $r h d^{6/5}\gg p^{1/5}$. By $p\asymp r^v/h$, this amounts to $h^6d^6\gg r^{v-5}$.

* For $v=4$ the last inequality is automatic. For $v=6$ use (13) if $\nu<6$, while $\nu\ge6$ makes $Y\ge r^6\gg p$.
* For $v=8$ and $\nu\le5$, cube the second part of (13). If $6\le\nu<8$, then $Y\ge r^6 h d^2$ and $r^2\ll h^8d^2\le h^9d^{10}$ by (13). Thus $Y^5\gg r^{32}/h^4\gg p^4$. The case $\nu\ge8$ gives $Y\gg p$.

**Case $v=10$.** If $\nu\ge8$, $Y\ge r^8\gg p^{4/5}$. Otherwise $r\ll h^2 d$, so $r h d^{6/5}\gg r^{3/2}\gg p^{3/20}$. Together with (12) this proves the first goal. For the second, if $h\le r^{1/6}$ then
$$
 h^6 d^6\gg r^6/h^6\ge r^5,
$$
as required. If $h\ge r^{1/6}$ then $p\ll r^{59/6}$, so $Y\gg p^{48/59-10/1001}$ by (10), with exponent strictly above $4/5$.

**Case $v=12$ for the first goal only.** If $\nu\ge9$, $Y\ge r^9\gg p^{3/4}$. Otherwise $r\ll h^2 d$. If $h\ge r^{1/4}$ then $p\ll r^{47/4}$, giving the exponent $40/47-10/101>3/4$ by (10). For $h<r^{1/4}$,
$$
 r h d^{6/5}\gg r^{11/5} h^{-7/5}\gg r^{37/20}\gg p^{3/20}.
$$
Apply (12). This completes the two prime-multiplier estimates.

## 8. Checks, interpretation and open work

The new script is in *Odd-perfect-transfer-checks.zip*. Run `python3 -B check_multiplier.py` with SymPy. The calculations below are finite diagnostics, separate from the proof. The script also checks the endpoint inequalities in §9 and the indicated power comparisons for even supplier exponents through 2048.

* Symbolic resultants were expanded in both degrees for each admissible $k$. The script checks the coefficient signs, homogeneity, the drop in degree in $d$, and the first three coefficients of the expansion in (9).
* There were 24,067 forced congruences at each of moduli $r^2$ and $r^3$ for $z=1$ and another 29,968 third-modulus tests with varying $z$. These tests choose a compatible $d$ directly, so the test exercises each congruence directly.
* The transfer identities were checked on 5,155 constructed inputs. These include 194 cases with $t>a$, 763 negative $v$ in the abc triple and 1,278 nonprimitive triples. The sets may overlap. The construction tests algebraic identities even when $P\le U$. The extra radical divisibility check ran on 220 inputs.
* The two prior formal solutions with $x=22021$ give respectively $U/D=18/13,2$ and $\gcd(m,\sigma(m))=7,819$. Neither matches a prime power. These small examples do not establish a growth law.
* I also reran the original `verify_overlap.py --direct` from the saved files. The four exact certificate thresholds and 1,603,800 two-prime spot checks agreed. The archive includes that output separately. The older certificates and the search through $10^{18}$ are not premises of the present proof.

**Independent review priorities.** Check the reduction to (1), including the sign of the triple and the divisor $g_0$ in (2). Recompute the six resultants and the first two carries, and review the $s\mid M$ split before using the lower bound on $C$. Check the $v=8,10,12$ endpoints independently. The small margins $40/47-10/101-3/4$ and $48/59-10/1001-4/5$ are deliberate. No independent peer review, formal verification or novelty claim is made.

**Next substantive targets.** The small-modulus proof loses information when a supply prime already divides $e$. Track the exact valuation $v_r(e)$ across multiple sources without spending a factor twice. Seek a bound for the full composite $x$, as opposed to its largest prime. On the original denominator conjecture, distinguish repeated contributions from a single supplier and those split across several suppliers. The present lower bound on repeated overlap does not make that distinction. A contradiction would require an incompatible upper bound on this restricted family, or a separate lower bound on $D(m)$ beyond what the cubic inequality currently suggests.

## 9. Direct consequence for a counterexample to the cubic bound

Here the letter $n$ is an arbitrary odd deficient integer with $4\nmid\sigma(n)$ and
$$
 n>10^{16}\operatorname{rad}(n)D(n)^3.
$$
Write $P=P^+(n)$, $U=U(n)$ and $D=D(n)$. **Under the single abc input at exponent $1.01$**, such a failure must satisfy
$$
 \boxed{P\ll n^{3/8}.} \tag{14}
$$
The proof also gives an unconditional bound in terms of the exponent of the component supplying $P$. The constant in (14) is not evaluated.

* If $P\le U<2D$, then $P^4<8n/10^{16}$. If $P^j\parallel n$ with $j\ge2$, then $P^4\le P^{2j}< nU<2nD$. Cubing gives $P^{13}<8n^4/10^{16}$.
* Otherwise $P\parallel n$ and $P>U$. The parity assumption forces $m=n/P$ to be a square. Take $x=P$ and $z=1$ in §§2–3. The unique supplier is $p^a$ with $a$ even. Necessarily $t\le a$ because $P+1<p^{a+1}$. Write $D=p^\ell D_0$ with $p\nmid D_0$, $0\le\ell\le a$. Then $D_0\mid e$ by the definition of $e$. As $d\ge p^t/2$ also at $t=0$, (1) gives
$$
 n\ge\frac{P^3d}{6p^\ell}\ge\frac{1}{9}P^{3-\ell/a}.
$$
The second step uses $p^a<dP$ and $d^{1-\ell/a}\ge1$, so the relaxed constant $1/9$ suffices. The failed bound gives independently
$$
 n>10^{16}P p^{1+3\ell}\ge 10^{16} P(2P/3)^{(1+3\ell)/a}.
$$
For $\ell\le a/2-1$ use the first inequality, and for $\ell\ge a/2$ use the second. This proves $n\ge P^{5/2+1/a}/9$ **without abc**. For $a=2,4,6$ this already implies (14).

For $a\ge8$ write $Q=\sqrt A/\operatorname{rad}(A)$ as in §3. Since $\operatorname{rad}(n)=P p\sqrt A/Q$ and $A=n/(P p^a)$, the failed cubic bound after squaring gives
$$
 n>10^{32} P p^{2-a}D^6/Q^2.
$$
Meanwhile (1)–(2) with $z=1$, $U<2D$ give
$$
 n\gg P^3 p^{a-4-2\delta(a+1)}Q^2/D^2.
$$
Multiply the first inequality by the cube of the second. The entire denominator cancels and a positive power of the repeated factors remains.
$$
 n^4\gg 10^{32}P^{10}p^{2a-10-6\delta(a+1)}Q^4 .
$$
The exponent of $p$ is positive, and $p^a>2P/3$. Thus
$$
 n\gg 10^8 Q\,P^{3-5/(2a)-(3\delta/2)(1+1/a)}.
$$
At $\delta=1/101$ the exponent increases with $a$ and its minimum here is $3-5/16-27/1616>8/3$. This proves (14). The displayed $10^8$ tracks its origin only and cannot be treated as an explicit numerical saving without controlling the abc constant.

The bottleneck at $a=6$ lies in $\ell=2$ or $3$. For all other $\ell$ in that case the two elementary estimates give an exponent strictly above $8/3$ on $P$. Any attempt to push (14) should retain $D_0$, $t$, and the exact valuation $v_p(\sigma(A))=6-\ell-t$ when $\ell>0$. This is a restriction on possible failures, not an example of one.
