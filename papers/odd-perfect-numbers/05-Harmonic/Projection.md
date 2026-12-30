# Quadratic rank beyond the logarithmic threshold

**Jacob Sussman** · AI-assisted proof draft for review

We strengthen [Triangular](Triangular.md) in two ways, using just its [rational higher abc hypothesis (A)](Triangular.md#1-the-rational-height-input). For the gcd argument we need only the three-term and four-term cases. The rank argument uses arbitrary fixed lengths. We have not rerun the [reported verification](https://math.mit.edu/~drew/abc/) of the source input, so we state the results conditionally.

Let $N$ be odd and perfect, $E$ its unique prime of odd exponent, and $k=\omega(N)-1$ the number of ordinary primes. For $p\mid N$ write $a_p=v_p(N)$ and $S_p=1+p+\cdots+p^{a_p}$. Define
$$
 r=\operatorname{rank}_{\mathbb F_2}
               \big(v_q(S_p)\bmod2\big)_{p\ne E,\ q\mid N}.
$$

**Theorem.** Under (A), for each fixed $B>0$ along any sequence with $k\to\infty$,
$$
                         \frac{2^r}{k(\log k)^B}\longrightarrow\infty . \tag{1}
$$
Here $2^r$ is the degree of the compositum of the ordinary quadratic fields. Moreover the conclusions of [Triangular, Section 5](Triangular.md#5-largest-factors-and-where-the-copies-go) hold under (A) alone. In particular if $r=O(\log k)$, for every fixed $\epsilon>0$ all but $k^{o(1)}$ ordinary rows have $a_p=2$ and every prime dividing $S_p$ is less than $p^\epsilon$.

We first prove (1) by reserving part of the rank for columns too large to occur in the squarefree parts being counted. We then give an independent proof of the gcd estimate using Siegel's theorem and a bound for binary forms. This second proof replaces the use of the frame hypothesis in Triangular. We use natural logarithms unless a base is indicated.

## 1. Rows sending substantial weight to high powers

It suffices for (1) to consider $r\le2\log_2 k$. Use [Triangular, Section 3](Triangular.md#3-the-leading-coefficient-for-quadratic-rank). The set $T$ of the Euler prime and all ordinary primes with exponent above two has size $t=k^{o(1)}$. Discard these rows and the quadratic rows with odd entries in quadratic columns. The latter columns have a basis supported in at most $2r$ ordinary rows, so the discarded count satisfies $D\le t+2r$.

Write $L$ for the kept rows without quadratic targets, and $J$ for those with a single quadratic target $y$ that is itself kept. We have
$$
                   k+1\le3D+2|L|+|J|.
$$
On $J$ the map to $y$ is injective and
$$
       x^2+x+1=c(uy)^2,\qquad y^2+y+1=dV^2,
$$
with $c,d$ squarefree and $c,u$ supported on $T$. On $L$ use the first equation with $y=d=1$.

Call $x\in J$ small if $\log(cdu)\le\lambda\log x$ for the constant in Triangular, Section 3. Then $c,u$ are bounded. If its successor $y$ is also small, $d$ is bounded too. By the fixed-coefficient unit equation there, only $O(1)$ such pairs exist. The successor map is injective, so at most $k/2+O(1)$ rows are small. It follows that $L$ and the nonsmall part of $J$ together have $\gg k$ members.

For some fixed $\eta>0$, after removing $k^{o(1)}$ rows from this collection we have
$$
                  \log\operatorname{rad}u\ge\eta\log x,\qquad
                  \log c\le(\eta/16)\log x.                          \tag{2}
$$
Indeed the spacing count in Triangular, Section 3 gives three alternatives. By its Section 2 the alternatives involving large $c$ or $d$ cost $k^{o(1)}$ rows, using injectivity for $d$. The second condition of (2) costs only another $k^{o(1)}$.

Discard rows supplying any $q\in T$ of exponent below $\sqrt k$, costing at most $t\sqrt k=o(k)$. List the ordinary $q\in T$ with $a_q\ge\sqrt k$ whose own row sends no odd entry to a quadratic column, in order
$$
                          q_1>q_2>\cdots>q_b .
$$
Put $j_0=\lceil\log k\rceil$. Let $\mathcal B$ consist of the Euler prime, ordinary high-exponent rows excluded by the odd entry test and the first $\min(j_0,b)$ listed primes. Thus $|\mathcal B|\le1+2r+j_0$.

Remove rows for which the primes in $\mathcal B$ dividing $u$ contribute at least $(\eta/4)\log x$ to $\log\operatorname{rad}u$. Mark those primes on such rows. Their unmarked radical has log at most
$$
           \log(cuy)-(\eta/4)\log x
                    \le (1+\eta/32-\eta/4)\log x+O(1)
$$
by (2). The triangular extraction of [Triangular, Section 2](Triangular.md#2-a-column-meeting-few-rows) bounds the number of removed rows by $k^{o(1)}$. Indeed a subfamily of size at least $k^\gamma$ for fixed $\gamma>0$ would require more than $O(\log k)$ different marked columns.

For each of the remaining $\gg k$ rows retain indices $i>j_0$ with $q_i\mid u$ and $\log q_i\ge(\eta/(2t))\log x$. The primes below this threshold contribute at most $(\eta/2)\log x$ in total. Thus
$$
                      \sum_{i\text{ retained at }x}
                       \frac{\log q_i}{\log x}\ge\eta/4 .             \tag{3}
$$
In particular $b>j_0$.

## 2. Counting the squarefree parts left after projection

For $j_0<i\le b$ project the full parity row space onto the prime columns $p$ with
$$
                      \log p>Z_i=(4t/\eta)\log q_i .
$$
For every fixed $A>0$ the image has dimension at least $A\log_2 i$ for all sufficiently large $k$, uniformly in this range of $i$.

To see this, take the first $i$ rows $q_j$ of the list. Mark their entries of multiplicity one in the projected columns. All unmarked primes of multiplicity one belong to $T$ by the odd entry test. Thus the unmarked radical $R_{q_j}$ satisfies
$$
          \log R_{q_j}\le \tfrac12\log S_{q_j}+tZ_i
                \le(\tfrac12+o(1))a_{q_j}\log q_j ,
$$
since $tZ_i/(a_{q_j}\log q_j)\le4t^2/(\eta\sqrt k)=o(1)$. Apply the triangular extraction with $\theta=1/4$. All the selected diagonal entries are one and their columns are in the projection. This gives the claimed dimension since $i\ge j_0\to\infty$.

If $x$ retains $i$ then $\log x\le(2t/\eta)\log q_i$. By (2), $\log c<Z_i$, so the entire parity row of $x$ lies in the kernel of this projection. There are at most $2^r i^{-A}$ possible values of $c$ for this index. For each such $c$, [Kernels, (11)](Kernels.md) gives a gap of at least $\log q_i$ between successive values of $\log x$, since $q_i\mid u$. Also $x\ge q_i$ since $q_i^2\mid x^2+x+1<(x+1)^2$. Hence the sum of $\log q_i/\log x$ for this $c,i$ is $O(\log(2t))$ by the harmonic sum. Summing (3), for $A>1$ we get
$$
             k\ll_A 2^r\log(2t)\sum_{i>j_0} i^{-A}
                    \ll_A 2^r(\log k)^{2-A}.
$$
Taking $A>B+2$ proves (1). $\square$

## 3. A fixed curve for the common divisors

We prove [Triangular, Section 4](Triangular.md#4-a-quadratic-row-supplying-a-second-quadratic-row) assuming only (A). Write $S(X)=X^2+X+1$. Suppose, to the contrary, that there are integer pairs $x,y\ge2$ with
$$
 S(x)=cU^2,\qquad S(y)=dV^2,\qquad H=\log x+\log y\to\infty,
$$
where $c,d$ are squarefree, $\log(cd)=o(H)$ and $\log\gcd(y,S(x))\ge\kappa H$ for some fixed $\kappa>0$. Since $\gcd(y,S(x))$ divides $c\gcd(y,U)^2$, we have $\log M\gg H$ for $M=\gcd(y,U)$. Both $\log x$ and $\log y$ are comparable to $H$.

Apply [Triangular, (1)](Triangular.md) to $x^3,y^3$. The radical divides
$$
                        x(x-1)cU\,y(y-1)dV/M.
$$
Indeed any prime dividing $M$ occurs in both $U$ and $y$ before the cancellation. The log of the displayed integer is at most $3H-\log M+o(H)$. With the error coefficient in that inequality sufficiently small, the pairs therefore lie eventually on one fixed nonzero polynomial in $x,y$. Substitution of cubes preserves nonvanishing.

Pass to a geometrically irreducible component containing infinitely many of the points. It is defined over $\mathbb Q$ because a distinct Galois conjugate would intersect it only finitely often. By [Siegel's theorem in the formulation of Alvanos, Bilu and Poulakis, page 2](https://arxiv.org/pdf/0907.2097#page=2), the smooth projective model has genus zero and at most two geometric points where either coordinate has a pole. There are nonsingular rational points, so this model is a projective line over $\mathbb Q$. The pole set contains a real point by compactness of the real line with its point at infinity and unboundedness of the values. Thus all its points are real by conjugation.

Use a rational parameter, writing the two functions as $x=A_1/B_1$ and $y=A_2/B_2$ with pairs of coprime integral binary forms of equal degrees within each pair. At coprime parameter values $(s,t)$ put $h=\log\max(|s|,|t|)$. We have $H\asymp h$. Indeed for each pair the maximum of the two absolute values has log equal to its degree times $h$ up to $O(1)$, by compactness on the unit boundary. The gcd of the two values is bounded by the fixed nonzero resultant, so integrality bounds each $|B_i(s,t)|$.

Write
$$
                    L_i=A_i^2+A_i B_i+B_i^2 .
$$
Let $D_0$ be the product of the distinct irreducible factors of $B_1B_2$, and $G$ the product of the distinct irreducible factors occurring to odd multiplicity in **at least one** of $L_1,L_2$. Use primitive integral representatives. The roots of $D_0$ are real whereas $L_i$ has no real projective root, so $D_0G$ is squarefree. Write $a=\deg D_0\in\{1,2\}$ and $b=\deg G$.

Outside finitely many primes dividing contents or pairwise resultants of distinct factors, any prime occurring to odd multiplicity in $G(s,t)$ divides $cd$. Indeed it hits just one factor, with odd valuation in some $L_i(s,t)$, and $L_i/B_i^2$ specializes to $S(x)$ or $S(y)$. Also $D_0(s,t)$ is bounded. Hence
$$
  \log\operatorname{rad}|D_0(s,t)G(s,t)|
               \le\tfrac12\log|G(s,t)|+\tfrac12\log(cd)+O(1)
               \le (b/2)h+o(h).
$$
The three-term case of (A) gives ordinary $abc$ for every fixed positive error exponent. The exceptional polynomial in two variables gives only finitely many exceptional ratios and primitivity then bounds their heights. Apply the [squarefree binary form consequence, Rudnick–Sarnak–Zaharescu, Appendix (A.2)](https://www.math.tau.ac.il/~rudnick/papers/rsz.pdf#page=20) to $D_0G$. The left side is at least $(a+b-2-o(1))h$, so
$$
                             a+b/2\le 2 .                            \tag{4}
$$

## 4. Two units and a common zero

Work over $\overline{\mathbb Q}$ and adjoin the square roots of $S(x),S(y)$ to the rational function field of the parameter. On the resulting smooth projective curve use
$$
      \alpha=2x+1+2\sqrt{S(x)},\qquad
      \beta=2y+1+2\sqrt{S(y)} .
$$
Each has product $-3$ with the expression using the opposite sign. Thus their zeros and poles lie over the original pole set. Both functions are nonconstant since $\alpha-3/\alpha=4x+2$ and similarly for $\beta$.

There are at most two points over the pole set. Indeed if $a=2$, (4) forces $b=0$ so both functions under the radicals are squares in the original geometric function field. If $a=1$ neither can be a square there, since the corresponding nonconstant unit would have zeros and poles confined to one point. Each of the two functions under the radicals must then have at least two points of odd order, by degree zero of its divisor and the square criterion on the projective line. Their union has size $b\le2$ by (4), since the denominator squares do not affect parity. Thus these sets coincide and the ratio is a square. The extension has degree two and there are at most two points over the sole pole.

Consequently the two principal divisors are nonzero integer multiples of the difference of the same two points. For integers $m>0$, $n\ne0$ we obtain
$$
                     \beta^{2m}\alpha^{-2n}=B_0\in\overline{\mathbb Q}^\times .
$$
The unbounded common divisor of $S(x)$ and $y$ divides the specializations of both $L_1$ and $A_2$. Their resultant must vanish. At a common geometric zero the coordinates are finite since $A_i,B_i$ have no common zero within each pair. There $S(x)=0$ and $y=0$. Lift to the cover. We have $\alpha^2=-3$ and $\beta=3$ or $-1$, so
$$
                  B_0\in\{3^{2m}(-3)^{-n},\ (-3)^{-n}\}
                                \subset\mathbb Q^\times .
$$

Now specialize instead at one of the original integral pairs, choosing a lift to the same cover. The radicals are $\pm U\sqrt c,\ \pm V\sqrt d$. Both $c,d$ exceed one since $z^2<S(z)<(z+1)^2$ for positive integers $z$. Whether $c=d$ or not, the field $\mathbb Q(\sqrt c,\sqrt d)$ has an automorphism negating both radicals, by independence of distinct nontrivial squarefree classes. It fixes $B_0$ and sends it to $3^{2m-2n}/B_0$. This forces $|B_0|=3^{m-n}$, contradicting both possible values because $m>0$.

Thus $\log\gcd(y,S(x))=o(H)$ as claimed. This was the only extra input in Triangular, Section 5 beyond (A). Its conclusions now follow. $\square$

The degree bound in (1) excludes every fixed power of the logarithm times $k$. It still allows, for example, quadratic rank twice $\log_2 k$, as well as much larger ranks. The argument supplies neither a finite list of candidates nor a proof of nonexistence.

[Finite checks](source/Projection-source/verify.py) test the projection count, spacing sum and the two possible values of the constant in the final contradiction. These checks do not verify the height hypothesis.
