# Independent quadratic characters forced by the divisor-sum equations

**Jacob Sussman** · AI-assisted proof draft for review

Let $N$ be odd and perfect. Write
$$
 k=\omega(N),\qquad a_p=v_p(N),\qquad
 S_a(x)=1+x+\cdots+x^a,\qquad S_p=S_{a_p}(p)\quad(p\mid N).
$$
Since $\prod_{p\mid N}S_p=2N$ and $S_p$ is even exactly when $a_p$ is odd, there is a unique prime $E$ of odd exponent, the Euler prime. Call the other primes ordinary. For each ordinary $p$ write
$$
                   S_p=c_p u_p^2,\qquad c_p\text{ squarefree},\qquad c_p,u_p>0 .
$$
Let $C$ be the number of distinct $c_p$. Let $r$ be the rank over $\mathbb F_2$ of the matrix with ordinary rows $p$, columns $q\mid N$ and entries $v_q(S_p)\bmod 2$. These rows record precisely the square classes of the $c_p$, so
$$
       [\mathbb Q(\sqrt{c_p}:p\mid N,\ p\ne E):\mathbb Q]=2^r,
       \qquad C\le 2^r .
$$
Indeed the sign characters of the square roots have a product equal to the trivial character exactly when the corresponding product of the $c_p$ is a square. Together the characters separate the elements of the Galois group. In [Escape, Theorem 10](Escape.pdf) the rank is taken over $\mathbb Q$ on the valuations at primes outside a chosen group of rows. Here we retain all columns and ask how many independent quadratic characters occur.

Write $\mathcal H$ for the primes dividing at least two different $S_p$, counting the Euler row as a possible supplier, and put $h=|\mathcal H|$. Every member of $\mathcal H$ divides $N$ since the factor 2 occurs only once. Outside $\mathcal H\cup\{E\}$, a prime $q\mid N$ receives its entire even exponent from one row. Thus every $c_p$ is supported on $\mathcal H\cup\{E\}$ and $r\le h+1$.

**Main results.** Use natural logarithms unless the base is indicated.

* Unconditionally, for each fixed even $A\ge2$, put $b_A=1+\#\{p\mid N:p\ne E,\ a_p>A\}$. Then
$$
                    k\le 3b_A+\exp(O_A(h+1)).                    \tag{1}
$$
* Assume the integer $abc$ inequality at $\epsilon=1/100$, namely $w\ll\operatorname{rad}(uvw)^{1+1/100}$ for coprime positive integers $u+v=w$, where the radical is the product of the distinct prime factors. Then
$$
     \log(2k)\ll h+1,\qquad \log(2k)\ll C+1,\qquad
     r\ge\log_2\log(2k)-O(1).                                  \tag{2}
$$
* Assuming the [rational logarithmic frame inequality (F) of Jets, Section 2](Jets.md#2-the-exact-height-input), we obtain
$$
        k\ll (C+1)^2\log(2+C),\qquad
        r\ge\tfrac12\log_2 k-\tfrac12\log_2\log(2k)-O(1).       \tag{3}
$$

The rank estimates follow from $C\le 2^r$ and $C\le k$. We use the two height inputs as hypotheses. The [finite checks](source/Kernels-source/verify.py) illustrate the argument. These bounds allow unbounded $k$.

## 1. Counting fixed exponents and consecutive quadratic rows

Let $B$ be any set of $t$ rational primes. A positive integer is supported on $B$ if all its prime factors belong to $B$, allowing 1. We use [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2). In a multiplicative subgroup of $(\overline{\mathbb Q}^{\times})^m$ of rank $s$, the equation $z_1+\cdots+z_m=1$ has at most $\exp((6m)^{3m}(s+1))$ solutions with no nonempty vanishing subsum on the left.

In a number field $K$, a unit outside a finite set $S$ of prime ideals is an element of $K^\times$ of valuation zero at every prime ideal outside $S$. This group has rank at most $[K:\mathbb Q]-1+|S|$ by the unit theorem and the valuation map at $S$. Thus for bounded degree and $S$ above $B$ and a bounded number of additional rational primes, the rank of any fixed Cartesian power of this group is $O(t+1)$, uniformly in the field.

**Lemma 1.** For each fixed even $a\ge4$, at most $\exp(O_a(t+1))$ integers $x\ge2$ have the squarefree part of $S_a(x)$ supported on $B$.

**Proof.** Put $n=a+1$, take a primitive $n$th root $\zeta$ and work in the fixed field $K=\mathbb Q(\zeta)$. Take $S$ to consist of the prime ideals above $B$ and the prime divisors of $2n$. The factors $x-\zeta^i$, $1\le i\le a$, of $S_a(x)$ are pairwise coprime outside $S$ since the roots of $X^n-1$ remain distinct there. Thus each factor has even valuation outside $S$.

There are at most $\exp(O_a(t+1))$ square classes in $K^\times$ with this property. To see this, for such an element $w$ write
$$
                (w)=\mathfrak a^2\prod_{\mathfrak p\in S}
                                      \mathfrak p^{\epsilon_{\mathfrak p}},
                 \qquad \epsilon_{\mathfrak p}\in\{0,1\},
$$
with $\mathfrak a$ a fractional ideal. For fixed parities and a fixed ideal class of $\mathfrak a$, two such elements differ by a square times a unit. The ideal class group and the unit group modulo squares of $K$ are finite, and $|S|=O_a(t+1)$.

Fix the three square classes of $x-\zeta^i$ for $i=1,2,3$. Adjoin square roots of representatives to obtain a field $L$ of degree at most $8[K:\mathbb Q]$ containing
$$
                         v_i=\sqrt{x-\zeta^i}\quad(1\le i\le3)
$$
for every solution with these classes. These are algebraic integers. Both $v_i-v_j$ and $v_i+v_j$ for $i\ne j$ are units outside the primes above $S$, since their product is $\zeta^j-\zeta^i$. Consequently
$$
                       \lambda=\frac{v_1-v_2}{v_1-v_3},
             \qquad 1-\lambda=\frac{v_2-v_3}{v_1-v_3}
$$
are nonzero units there. The two-term equation gives at most $\exp(O_a(t+1))$ values of $\lambda$.

In fact $\lambda$ determines $x$. Put $D=v_1-v_3$. Expressing $2v_1$ first with $v_2$ and then with $v_3$ gives
$$
       \lambda D+\frac{\zeta^2-\zeta}{\lambda D}
            =D+\frac{\zeta^3-\zeta}{D}.
$$
As $\lambda\ne1$, this determines $D^2$, hence $v_1^2$ and $x$. Summing over the triples of square classes proves the lemma. $\square$

**Lemma 2.** There are at most $\exp(O(t+1))$ integers $x\ge2$ for which $S_2(x)$ is supported on $B$. There are also at most $\exp(O(t+1))$ pairs of integers $x,y\ge2$ satisfying
$$
                 S_2(x)=c(uy)^2,\qquad S_2(y)=d z^2,             \tag{4}
$$
where $c,d$ are positive squarefree integers, $u,z$ are positive integers and $c,d,u$ are supported on $B$.

**Proof.** For the first assertion let $\omega$ be a primitive cube root of unity. Both $x-\omega$ and $x-\omega^2$ are units outside the primes above $B$ in $\mathbb Q(\omega)$, since their product is $S_2(x)$. Divide their difference by $\omega^2-\omega$ and apply the two-term equation, adding the prime 3 to the support. The first term determines $x$.

For (4) fix $c,d$, at a cost of at most $4^t$ choices. In $\mathbb Q(\sqrt c,\sqrt d)$ take the positive square roots and put
$$
 \begin{aligned}
 P&=2\sqrt c\,u y+(2x+1), &P'&=2\sqrt c\,u y-(2x+1),\\
 Q&=2\sqrt d\,z+(2y+1),   &Q'&=2\sqrt d\,z-(2y+1).
 \end{aligned}
$$
The identity $4S_2(x)=(2x+1)^2+3$ and its counterpart at $y$ give $PP'=QQ'=3$. Thus all four numbers are positive algebraic integers and units away from 3. Since $(P+P')/(\sqrt c\,u)=4y=Q-Q'-2$, we have
$$
           \frac{P}{\sqrt c\,u Q}+\frac{P'}{\sqrt c\,u Q}
                     +\frac{Q'}{Q}+\frac{2}{Q}=1.                \tag{5}
$$
All four terms are units outside the primes above $B\cup\{2,3\}$. Positivity excludes any vanishing subsum. The field has degree at most four, so the four-term bound is $\exp(O(t+1))$. The last term determines $Q$, hence $Q'$ and $y$. The ratio of the first two terms determines $P/P'$, hence $P,P'$ by positivity and $PP'=3$, and therefore $x$. Including all choices of $c,d$ gives the result. $\square$

## 2. Counting suppliers

Assign each prime outside $\mathcal H\cup\{E\}$ in $N$ to its unique supplier. The number of assignments is at most $k$, so the number of rows receiving at least two assignments is at most the number receiving none.

Write $g$ for the number of rows with $a_p\ne2$, including the Euler row. Lemma 1 with $B=\mathcal H\cup\{E\}$ gives $g\le b_A+\exp(O_A(h+1))$. Quadratic rows receiving no assignments number at most $\exp(O(h+1))$ by Lemma 2. Consequently at most $g+\exp(O(h+1))$ rows receive multiple assignments. At most $g$ quadratic rows have a sole assignment $y$ with $a_y\ne 2$. The remaining quadratic rows with a sole assignment satisfy (4), since all factors apart from $y^2$ are supported on $B$. Apply Lemma 2 again. Summing the bounds proves (1).

We will also need a version that allows many primes with several suppliers. Put
$$
 B=\{E\}\cup\{p\ne E:a_p\ge12\},\qquad t=|B| .
$$
Call ordinary rows with $4\le a_p\le10$ intermediate and let $m$ count them. At most $10r$ ordinary rows have any odd entry in a column outside $B$. Indeed a basis of these columns has at most $r$ elements, each supported on at most ten rows by the column total. Outside the union of their supports all the columns vanish modulo two.

Keep the quadratic rows without such an odd entry, except that we also discard any sending a factor to an intermediate column. The latter deletion costs at most $10m$ rows. Including the nonquadratic rows, the total discarded count $D$ thus satisfies
$$
                            D\le t+11m+10r .
$$
Each kept row $x$ supplies only primes in $B$ and quadratic columns. Any quadratic column it supplies receives its full two copies from this row alone. Let $L$ count kept rows supplying no quadratic column and $J$ those supplying precisely one quadratic column $y$ with $y$ itself kept. The number supplying at least two quadratic columns is at most $D+L$, since at most $k$ assignments are available. Single assignments to discarded columns cost at most $D$ more. Therefore
$$
                             k\le 3D+2L+J .                         \tag{6}
$$
The rows counted in $J$ satisfy (4) with $c=c_x$, $d=c_y$ and $u$ supported on $B$. In particular $x\mapsto y$ is injective here. For $L$, use the first equation with $y=1$.

## 3. A collision between two large prime powers

Use the following hypothesis for (2). For pairwise coprime positive integers $A_1+A_2=A_3$ assume
$$
          A_3\le K\,\operatorname{rad}(A_1 A_2 A_3)^{101/100}.       \tag{7}
$$
Here $\operatorname{rad}$ is the product of distinct prime factors. This is the instance $\epsilon=1/100$ of the constant-multiplier variant in [Sutherland's report on ClassicalABC](https://math.mit.edu/~drew/abc/), which reports passing checks. We have not rerun that verification. We may take $K\ge1$.

**Lemma 3.** Under (7), $t\le C+O_K(1)$.

**Proof.** In an ordinary row with $n=a_p+1\ge13$ put
$$
          Y=p^n=1+cw,\qquad c=c_p,\quad w=(p-1)u_p^2 .
$$
The radical in (7) for $1+(Y-1)=Y$ is at most $p(p-1)c u_p=p(Y-1)/u_p$. Consequently
$$
 \log u_p\le\log p+\tfrac1{101}\log Y+O_K(1),\qquad
 \log w\le(3/13+2/101)\log Y+O_K(1).
$$
If two different such rows have the same $c$, denote the second by primes on the symbols and let $g_0=\gcd(w,w')$. Then
$$
                    Y(w'/g_0)-Y'(w/g_0)=(w'-w)/g_0 .
$$
The first two terms are coprime by $\gcd(Y,w)=\gcd(Y',w')=1$, distinct prime bases and cancellation of $g_0$. The difference is nonzero since $Y\ne Y'$. Move the smaller term to give a positive sum. The largest term is at least $\max(Y,Y')$ and the radical at most $p p' w w'\max(w,w')$. For $H=\max(\log Y,\log Y')$, (7) gives
$$
 H\le \frac{101}{100}\left(\frac2{13}+3\left(\frac3{13}+\frac2{101}\right)\right)H+O_K(1).
$$
The coefficient is $1189/1300<1$. Only bounded prime powers can occur in a collision, proving the claim after adding the Euler row. $\square$

For (2) first use (1) with $A=10$, $b_A=t$ and $C\le 2^{h+1}$. Next use (6). Lemma 1 gives $m\le10r+\exp(O(t+1))$, ignoring the rows with an odd entry outside $B$. Lemma 2 bounds $L+J$ by $\exp(O(t+1))$. Since $r\le C$, Lemma 3 gives the second part of (2).

## 4. Two consequences of the logarithmic frame input

For the rest of the argument assume [(F) as stated in Jets, Section 2](Jets.md#2-the-exact-height-input). This is the rational frame input drawn from the [anonymous development](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79). We have not audited its proof. No assertion on Langlands reciprocity is used.

For clarity, use the field of rational sequences of log height $O(H)$ along a nonprincipal ultrafilter, $H\to\infty$. On a finitely generated subfield over $\mathbb Q$ of transcendence degree $s$ take a basis $D_j$ of rational derivations and a fixed finite list of frames $f=(f_1,\ldots,f_s)$ with nonzero $J(f)=\det(D_jf_i/f_i)$. At each place choose any listed frame $f(v)$, varying also with the sequence index. The hypothesis is
$$
 \sum_v \log|J(f(v))|_v -
 \sum_{\ell:\ \exists i,\ |f_i(\ell)|_\ell\ne1}\log\ell
 \le o(H),                                                        \tag{8}
$$
where $\ell$ denotes a finite prime and we use the usual product-formula normalization.

This includes (7). In a countersequence let $H=\log A_3$ and $z=A_1/A_3$ of log height $H$, transcendental over $\mathbb Q$ in the sequence field. Use $d/dz$ and the frame $z$ except at primes dividing $A_2$ and at infinity, where we use $1-z$. Relative to the baseline $1/z$ of product one, the determinant gains $\log A_2$ at finite places and $\log(A_1/A_2)$ at infinity. Choose $A_1\ge A_2$ so that the total is $H+O(1)$. Truncation costs at most $\log\operatorname{rad}(A_1A_2A_3)$. This proves the required implication.

**Lemma 4.** Let $x_i\ge2$ be integer sequences algebraically independent over a finitely generated field of sequences of height $o(H)$, with $\log x_i=O(H)$. Let $P_i$ be squarefree nonconstant polynomials of fixed degree over this field with integral sequence coefficients. For a fixed number of variables,
$$
 \sum_i\log|P_i(x_i)|-\log\operatorname{rad}\left|\prod_i P_i(x_i)\right|
                     \le\sum_i\log x_i+o(H).                       \tag{9}
$$

**Proof.** Append a transcendence basis of the coefficient field to the $x_i$, using derivations dual to logarithmic differentials for the basis and ordinary differentials for the $x_i$. Keep this basis in every frame. The determinant is the product of the remaining one-variable logarithmic derivatives. At infinity take all $x_i$. At a finite prime dividing $P_i(x_i)$ use $P_i(x_i)$ in the $i$th slot. At any other finite prime take whichever of $x_i,x_i+1$ is a unit. The latter slots cost nothing. In the former slots the determinant gains the valuation of $P_i(x_i)$ less that of $P_i'(x_i)$. At primes where the latter valuation exceeds the former we may instead choose a unit slot. Thus the total finite gain is at least the first sum in (9) minus the sum of log gcds with the derivatives. These gcds divide the nonzero resultants, of log size $o(H)$ by the fixed degrees. The truncation counts a prime once even for simultaneous zeros, and the appended basis costs $o(H)$. This proves (9). $\square$

**Lemma 5.** For each fixed even $a\ge4$ there are $O_a(1)$ integers $x\ge2$ with any one prescribed squarefree part of $S_a(x)$. Also for all pairs (4),
$$
                        \log x\ll1+\log c+\log d+\log u .            \tag{10}
$$

**Proof.** All integral pairs $x,x'\ge2$ with $S_a(x)S_a(x')$ a square lie on one nonzero polynomial over $\mathbb Q$. Otherwise enumerate the nonzero rational polynomials in two variables and successively choose pairs avoiding the zeros of the product of the first $j$ polynomials. Then $H=\log x+\log x'$ tends to infinity and $x,x'$ are algebraically independent over $\mathbb Q$ in the sequence field. Taking both polynomials in (9) equal to $S_a$, the square condition gives $(a/2)H\le H+o(H)$, impossible. For the resulting fixed polynomial only finitely many vertical fibers can be the whole line. In a class containing some $x$ outside these fibers, all members lie among the roots in the second coordinate for this $x$. Classes entirely within the exceptional first coordinates are also bounded. This proves the first claim, in particular $m=O(C)$.

If (10) fails, pass to a sequence with $H=\log x$ tending to infinity and $c,d,u$ of log height $o(H)$. Then $\log y=H+o(H)$ by (4), so $y$ is transcendental over $\mathbb Q(c,d,u)$ in the sequence field. Indeed a root of a fixed-degree equation with coefficients of log height $o(H)$ has height $o(H)$ by clearing denominators and the root bound. Use
$$
                        P(Y)=(4cu^2 Y^2-3)S_2(Y).
$$
This is squarefree since the two quadratics have simple roots, respectively real and nonreal. Also $P(y)=d((2x+1)z)^2$ has log size $4H+o(H)$ and log radical at most $2H+o(H)$. This contradicts (9). $\square$

## 5. Spacing when the squarefree part is fixed

Suppose $S_2(x_i)=c U_i^2$ for $2\le x_1<x_2$, with the same $c$ and $U_i>0$. Write $X_i=2x_i+1$. Then
$$
 |X_1U_2-X_2U_1|
 =\frac{3(X_2^2-X_1^2)}
        {2\sqrt c\,(X_1\sqrt{X_2^2+3}+X_2\sqrt{X_1^2+3})}
 <\frac{3x_2}{4\sqrt c\,x_1}.
$$
This is a nonzero integer divisible by $\gcd(U_1,U_2)$. In particular
$$
      \log x_2-\log x_1>\log(4/3)+\tfrac12\log c+\log\gcd(U_1,U_2). \tag{11}
$$

Apply (10) to $J$ and use $y=1,d=1$ for $L$, where (10) holds directly. There is a fixed small $\eta>0$ such that, apart from bounded $x$, one of the following occurs.

* $\log c\ge\eta\log x$.
* $\log d\ge\eta\log x$.
* $\log\operatorname{rad}u\ge\eta\log x$.

Indeed (9) with $S_2(x)$ gives $\log\operatorname{rad}S_2(x)\ge\log x-o(\log x)$, since an unbounded integer sequence is transcendental over $\mathbb Q$ along a filter on which it tends to infinity. Hence
$$
   \log\operatorname{rad}u\ge\log x-\log c-\log y-o(\log x)
                     \ge\log u-\tfrac12\log c-o(\log x).
$$
Together with (10) this gives the alternatives, by taking $\eta$ sufficiently small.

In the first case (11) allows $O(1)$ values of $x$ per $c$. In the second, $y\le\sqrt{S_2(x)}<x+1$ gives $\log y\le\log d/\eta$, so (11) for $y$ allows $O(1)$ values per $d$. The assignment to $y$ is injective. Thus these two cases cost $O(C)$ in total.

In the third case, for a given $x$ keep the primes $q\mid u$ satisfying
$$
                      \log q\ge\frac{\eta}{2t}\log x .
$$
The retained sum of $\log q/\log x$ is at least $\eta/2$ since at most $t$ primes were available. Fix $c$ and one $q\in B$. For the increasing list of $x$ retaining this $q$, the first satisfies $\log x\ge\log q$ because $q^2\mid S_2(x)<(x+1)^2$. Successive log sizes differ by at least $\log q$ by (11). All are at most $(2t/\eta)\log q$. The total of $\log q/\log x$ on this list is therefore at most the harmonic sum through $\lfloor2t/\eta\rfloor$. Summing over $q$ and $c$ yields
$$
                       L+J\ll 1+C+Ct\log(2t).
$$
Under (F), Lemmas 3 and 5 give $t=O(C+1)$ and $m=O(C)$. Substitution in (6) proves (3). $\square$

## 6. What this excludes

By (1), if $h=o(\log k)$, for each fixed even $A$ at least $(1/3-o(1))k$ exponents exceed $A$. The collision argument prevents this escape under (7). Under (F) the quadratic characters themselves must generate a field of degree $\gg\sqrt{k/\log(2k)}$. This uses divisibility and column totals before any comparison of Galois representations. The equations still permit large rank as far as these estimates show. There is no upper bound here that conflicts with (3).
