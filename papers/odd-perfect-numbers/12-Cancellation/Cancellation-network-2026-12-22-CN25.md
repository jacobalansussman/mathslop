# A uniform bound from the cancellation network

**CN25 · 22 December 2026 · Jacob A. Sussman’s odd-perfect-number project**  
AI-assisted mathematical draft for independent review

## Main result

For an odd perfect number $N$, put $a_x=v_x(N)$, and call $z$ shared if at least two different rows $\sigma(x^{a_x})$ are divisible by $z$. Let $F$ be the shared Fermat primes, i.e. those with $z-1$ a power of two. Let $M$ be all other shared primes.

[RC22](Reciprocity-cuts-2026-12-22-RC22.md) gives the capacity bound

$$
|F|\le 1+\sum_{r\in M}(a_r-1). \tag{1}
$$

**Theorem.** Equality in (1) requires $3,5,17\in F$. It also requires $|F|\ge16$, a member of $M$ of exponent at least 16, and the Euler prime to be the largest prime factor. In particular, if any of $3,5,17$ is not shared, one may remove the additive one in (1), for arbitrary sizes, counts and exponents.

The quantitative point is a uniform estimate in the equality case. With $S$ the support of $N$ and natural logarithms,

$$
\sum_{p\in S\setminus F}\log\frac p{p-1}<0.204,
\qquad
\text{and if }17\notin F\text{ then this sum is }<0.058. \tag{2}
$$

The conclusion about 17 uses the second estimate as a contradiction hypothesis. All primes outside $F$ are counted, including terminals and shared vertices with no direct Fermat supplier. These were the two residual sets in [SC24](Strict-capacity-2026-12-22-SC24.md).

The idea from learning theory is to use the same averaging rule at every merger, then estimate how a residual at one vertex affects all the others. The main arithmetic work is to show that discarding long paths preserves the direction of growth. This permits one network to answer every size-threshold question. Section 5 uses a published exponent bound to put even very large local exponents within range of that count.

The proof uses classical results listed below and the finite rational estimates in the accompanying checker. No general nonexistence result, novelty claim, formal verification, empirical neural-network training or complexity assumption is involved.

## 1. Exact structure at equality

Write $G_L(x)=1+x+\cdots+x^{L-1}$, $n_x=a_x+1$, and let $q$ be the Euler prime. The single factor of 2 in $\sigma(N)$ gives $q\equiv a_q\equiv1\bmod4$ and all other exponents even. Call the latter bases regular. For every odd prime $z$,

$$
\sum_{x\in S}v_z(G_{n_x}(x))=a_z.
$$

Call a positive entry active if the order of $x$ modulo $z$ exceeds two. It cannot then go to a Fermat prime since $4\nmid n_x$. Each divisor $d>2$ of $n_x$ needs its own active recipient of order $d$ by the cyclotomic argument in [FC23, §1](Fermat-capacity-2026-12-22-FC23.md) (equivalently the primitive divisor theorem for $x^d-1$ with odd $x\ge3$, $d>2$). Counting, with $\tau$ the number of divisors,

$$
|S|-1+\sum_{x\ne q}(\tau(n_x)-2)+2(\tau(n_q/2)-1)
\le \#\{\text{active entries}\}
\le |S|-|F|-|M|+\sum_{r\in M}a_r.
$$

Assume equality in (1) from now on. All the excess terms vanish. The Euler row has $a_q=1$, the prime $q$ is unshared and $(q+1)/2$ is supported on $F$. Every unshared prime has one active supplier. In particular **every Fermat prime of $S$ belongs to $F$**. Every $r\in M$ has $a_r$ distinct active suppliers paying exactly one copy each. All inactive payments go to $F$.

Every regular row has odd prime length $L=n_x$ and a unique active target $y$. The exact equation is

$$
G_L(x)=L^\epsilon y^b,\quad \epsilon\in\{0,1\},\qquad
b=\begin{cases}1&y\in M\cup\{q\},\\ a_y&\text{otherwise}.\end{cases} \tag{3}
$$

An inactive factor requires $x\equiv1\bmod L$ and $L\in F$ and has valuation one by lifting. We call this case normalized. Thus all the constraints used to define the network are integer constraints.

We recall two details from FC23 and SC24.

* Every $f\in F$ sends its whole row to $r_f=G_{n_f}(f)\in M$. There is no inactive factor since $f-1$ is a power of two. A full unshared regular payment would be a square, possible only as $G_5(3)=11^2$ by [1]. Then $G_3(11)=7\cdot19$ has two active recipients, impossible. For the Euler alternative let $g$ be the least prime divisor of $(q+1)/2$. Then $2(g-1)\mid q-1$, since each such prime divisor is $1\bmod(g-1)$. If $q=G_L(f)$, lifting gives $v_2(q-1)=v_2(L-1)+v_2(f+1)-1\le v_2(L-1)+1$. Hence $g-1\mid L-1$ and $G_L(f)\equiv1\bmod g$ (direct for $g=f$, otherwise use $g\nmid f-1$). But $q\equiv-1\bmod g$.
* The return of 3 cannot coincide with that of another Fermat prime. It is $4\bmod9$ and $1\bmod4$. For $f>3$ Fermat, $f\equiv1\bmod4$ and $f\equiv5$ or $8\bmod9$. Matching modulo 4 would require the prime length $K\equiv1\bmod4$, excluding 3, hence $K\equiv1$ or $5\bmod6$. The sums $G_K(f)$ are then 1 or 7 modulo 9.

## 2. Which rows can be followed by an unshared regular prime?

Every such step is normalized by the square result just used. Its label $L$ is either 3 or at least 17. We justify the exclusion of 5 in the appendix by a short 2-isogeny descent.

For $L=3$, Nagell’s theorem [2] on $x^2+x+1=3y^n$ gives $a_y=2$ when $x,y>1$ and $a_y$ is even. Also $y\equiv1\bmod3$ by its order. Thus the next step again has label 3 and is normalized, whether or not it ends the path.

All these unshared primes for label 3 have small total reciprocal weight. Put $u=2y,\ v=(2x+1)/3$ so that $u^2-3v^2=1$. Positive solutions have $u+v\sqrt3=(2+\sqrt3)^j$ by the elementary Pell recurrence. Even $u$ selects odd $j$. The first $y$ are $1,13,181,\ldots$ and successive terms increase by a factor at least 13 by the recurrence $y_{i+2}=14y_{i+1}-y_i$. The value 13 gives even $x=22$. Hence

$$
\sum_{\text{label 3}}\frac1{y-1}\le\frac1{180}\frac{13}{12}<0.007. \tag{4}
$$

## 3. A size increase across every compressed path

Start at $r\in M$ and follow the unique active edges through unshared regular primes until the next $z\in M\cup\{q\}$. A cycle of only unshared regular primes cannot occur. The product $P$ of their full components would divide $\sigma(P)$, yet $1<\sigma(P)/P<2$ by multiplicativity and the missing Euler component. Uniqueness of the predecessor at each such prime and §1 show that these path interiors, including the last unshared source, partition the unshared regular primes. A path from a Fermat prime goes directly to $M$.

**Growth lemma.** Every resulting arrow $r\to z$ satisfies $z>r^{6/5}$. Every intermediate unshared prime $y$ satisfies $y^{a_y}>r$ and $y<z$.

Write the sources along the path as $x_0=r,\ldots,x_k$, with $x_k$ sending to $z$. Put $m_i=x_i^{a_{x_i}}$, $w_i=\log_2 m_i$ and

$$
t_i=v_2(x_i-1)+v_2(a_{x_i}).
$$

Each step to an unshared regular target satisfies

$$
m_i/L_i<m_{i+1}=G_{L_i}(x_i)/L_i<m_i,\qquad
t_{i+1}\le v_2(m_{i+1}-1)=t_i-1, \tag{5}
$$

where $L_i=a_{x_i}+1$. Indeed in $G_L(1+u)-L$ the linear term $\binom L2u$ has valuation $v_2(L-1)+v_2(u)-1$. The higher terms $\binom L{j+1}u^j$, $j\ge2$, have strictly larger valuation by $v_2(j(j+1))\le j-1$ and the binomial identity used in SC24. Division by odd $L$ preserves this. The inequality follows by lifting for the even exponent at the child. Also, at **every normalized source**, $2^{t_i}\le (x_i-1)(L_i-1)/L_i < x_i$ since $L_i\mid x_i-1$.

**Long initial label.** Suppose $L_0\ge17$ and the first row is normalized. Count the normalized rows, including the last source if normalized, by $b$. They form a prefix. Write $R=\log_2 r$, $a=a_r$. Then $b\le t_0<R$, $w_0=aR$ and at every normalized row

$$
L_i\le 3a_{x_i}/2\le 3w_0/(2t_i).
$$

The $t_i$ used here are distinct positive integers. Thus the **total loss** from division by labels is at most

$$
\sum\log_2 L_i\le\log_2\frac{(3w_0/2)^b}{b!}
\le b\log_2\frac{3e w_0}{2b}
\le R\log_2(3ea/2)<aR/2. \tag{6}
$$

The middle expression increases up to $3w_0/2$. The last inequality holds at $a=16$ and persists since $a/2-\log_2(3ea/2)$ is increasing there. Each payment before division exceeds the source component, so $z>\sqrt{m_0}$ and all intermediate components also exceed $\sqrt{m_0}$. Their bases are below $\sqrt{m_0}$ by (5). This is the essential estimate that does **not** require a direct Fermat supplier at $r$.

**Initial label 3.** The normalized path now has only label 3, by §2. Put $s=v_2(r-1)$. If $k\ge1$, (5) gives $v_2(m_1-1)=s$ and the valuations of subsequent full components decrease by at least one. Odd squares are $1\bmod8$, so $k\le s-2$.

We need the input to $r$ just once. Any one of its unit suppliers gives $r=G_{a+1}(x)/(a+1)^\epsilon$ for even $a\ge2$. Then $2^s\le\sqrt{3r}$. In the pure case lifting gives $2^s\le a(x+1)/2$ and $a/2\le x^{a/2-1}$. In the normalized case $2^s\le a(x-1)/2$ by (5). For $a=2$ use $3r>x^2$. For $a\ge4$ use $x>a+1$, $r>x^{a-1}$ and $a/2\le x^{(a-3)/2}$ (at 4 use $x>5$, then increase $a$ by two).

Thus if $k\ge1$,

$$
z>r^2/3^{k+1}\ge 3r^2/3^s
\ge 3^{1-\log_2(3)/2}r^{2-\log_2(3)/2}>r^{6/5}.
$$

All intermediate components satisfy the same lower estimate and their bases are less than $r$. If $k=0$, $r>3$ and $z>r^2/3>r^{6/5}$.

**Other starts.** A pure row at the start goes directly to $z>r^2$, including Fermat starts. A normalized 5 goes directly to $z>r^4/5>r^2$. This completes the proof.

The compressed graph therefore has no cycle. All paths end at $q$, the largest prime. Each $r\in M$ has exactly $a_r$ distinct predecessors in this graph, since a regular source never splits its active output. The least member of $M$ has only Fermat predecessors, with at least one $\ge17$ by §1. In particular all of $M$ is at least 307.

## 4. A common residual operator at every threshold

Cut the compressed graph at any real $T\ge3$, keeping $V_T=(F\cup M)\cap[1,T]$. We omit $q$. No predecessor of a retained vertex is lost by §3. Form the matrix

$$
B_{ru}=\begin{cases}1/a_r&r\in M,\ u\to r\text{ in the compressed graph},\\0&\text{otherwise}.\end{cases}
$$

The rule is shared across all layers. Each merger averages its actual incoming unit slots. These fractions encode counts after the integer balances have been imposed. An unequal payment cannot be replaced by a unit in this argument.

Rows sum to one at mergers and zero at Fermat inputs. Each column sums to at most $1/2$ since it goes to at most one merger, which has at least two parents. Hence with $D=I-B$ and $\mathbf 1$ the constant signal,

$$
D\mathbf1=\mathbf1_{F\cap V_T},\qquad
\|B\|_1\le1/2,\quad \|B\|_\infty\le1,\quad \|B\|_2\le1/\sqrt2.
$$

This is an exact linear residual model. In particular

$$
|M\cap V_T|\le |F\cap V_T| \tag{7}
$$

by $\|\mathbf1\|_1\le 2\|D\mathbf1\|_1$. The same estimate holds with arbitrary input signals in the form $\|v\|_1\le 2\|Dv\|_1$. If a proposed cut omits suppliers, each omitted slot at $r$ adds $1/a_r$ to the residual there. Thus (7) incurs at most twice the sum of those missing fractions on the right. This explains why preserving the direction of **every** path matters.

The connection to learning is precise. In least squares with loss $\|Dv-b\|_2^2/2$, gradient descent with step $2/3$ sends the residual $e=Dv-b$ to $(I-\tfrac23DD^\top)e$. The singular values of $D$ lie between $1-1/\sqrt2$ and $1+1/\sqrt2$, so the residual contracts by at most $2\sqrt2/3$ in Euclidean norm per iteration, independently of size and depth. The counting proof uses the stronger one-sided column estimate. No convergence experiment is required. Without the division by the actual number of inputs, a merger of $a$ signals can have row norm $\sqrt a$. With a long chain of one-input vertices left in place, the column contraction can fail. The growth lemma justifies removing those vertices before taking the threshold.

### Two ways to read the same count from a learning problem

The project's [Learning Note 1, pp. 2–3 and 17](https://github.com/jacobalansussman/mathslop/blob/d574f697648650ee9cafe43f8c3ae01073aa0097/papers/geometry-of-learning/Learning-geometry.pdf) suggests testing both the integrated error and the recoverability of a quantity outside the loss. Here both tests recover the size of a threshold set exactly. Write $b=\mathbf1_{F\cap V_T}$, $n=|V_T|$ and suppose $n>0$.

1. **Area.** Use the one-block representation $D$ with starting residual $b$, without unit normalization. For $\dot e=-DD^\top e$ the eigencomponent integrals give

$$
2\int_0^\infty \|e(t)\|_2^2\,dt
=b^\top(DD^\top)^{-1}b=\|D^{-1}b\|_2^2=n.
$$

If instead one unit of effort is split in fixed proportions $\pi_j$ among the individual columns of $D$, the same calculation with $D\operatorname{diag}(\pi)D^\top$ gives twice the area $\sum_j1/\pi_j\ge n^2$. Equality holds for uniform weights. Omitting a column gives infinite area since the unique coefficient vector uses all columns. These are different effort conventions.

2. **Recovery.** Given the observations $Dv$ and the unobserved total $\mathbf1^\top v$, seek one readout $w$ with $D^\top w=\mathbf1$. Compute it backwards. At an outgoing boundary put $w_u=1$. Otherwise put $w_u=1+w_r/a_r$ where $u\to r$. By strict growth this terminates and $1\le w_u<2$. It follows that

$$
n=w^\top b=\sum_{f\in F\cap V_T}w_f<2|F\cap V_T|.
$$

This slightly strengthens (7). An observation error of $\ell^1$ norm $\eta$ causes less than $2\eta$ error for $\eta>0$. The readout depends on the retained graph. Small training error alone would not identify the total without this dual identity. Both calculations are proved here directly, independently of the more general claims in the learning draft.

## 5. Bringing the terminal primes into the count

Fix a Fermat label $f\ge17$ and count unshared regular primes $y\le X$ received via $G_f(x)=f y^{a_y}$, including last sources on compressed paths. Call the number $A_f(X)$.

We use Bérczes, Evertse and Győry [3, Theorem 2.3]. Over the rationals with just the infinite place, take the separable polynomial $G_f$ of degree $n=f-1$, coefficient multiplier $b=f$ and their joint logarithmic height $\widehat h=\log f$. Their bound gives

$$
a_y\le (10n^2)^{40n} f^{11n}\le f^{131f}. \tag{8}
$$

The exponent two is trivially covered. The hypotheses on the base of the power hold because $y$ is a prime. This very large estimate will only be used through its logarithm.

Put $u=\log_2 X$ and $\ell=\log_2 f$. For $X\ge2$, the starting vertex $r$ of each such path satisfies $\log_2 r < \log_2(y^{a_y})\le f^{131f} u$ by the growth lemma. By (7) the number of possible starts is bounded by the number of Fermat primes up to that threshold. Counting possible indices $j\ge0$ of $2^{2^j}+1$ gives at most $1+131 f\ell+\log_2 u$ starts (zero if the threshold is too small). On any one path, each nonterminal such $y$ is itself a normalized source with $t_i<\log_2 y\le u$. These indices strictly decrease. Allow one further terminal regardless of its own exponent. Consequently

$$
A_f(X)\le (1+u)(1+131 f\ell+\log_2 u). \tag{9}
$$

The use of the exponent bound before the threshold count is essential. Small base alone does not imply small component.

### Large bases

Split $y>f^7$ into $(2^j f^7,2^{j+1} f^7]$, $j\ge0$. At each upper endpoint the two factors in (9) are at most $8\ell(j+1)$ and $134 f\ell(j+1)$ respectively, using $\log_2 u\le u$. Thus

$$
\sum_{f\ge17}\ \sum_{\substack{y>f^7\\\text{label }f}}\frac1{y-1}
\le 1072\sum_f\frac{\ell^2}{f^6}\sum_{j\ge0}\frac{(j+1)^2}{2^j}
\le \frac{12864}{17^5}\frac{32}{31}<0.010. \tag{10}
$$

Here $\ell^2\le f$ for $f\ge17$ and consecutive possible Fermat labels at least double. The lower endpoints are integers, so $y-1$ is at least the lower endpoint.

### Small bases

By the active order, $y=2fk+1$. For $y\le f^7$ we need $k\le f^6/2$. For $f\ge65537$ the harmonic bound without primality gives $(1+6\log f)/(2f)$ per label. With $f=2^d+1$, $d=16,32,64,\ldots$, these are bounded by $(6d+7)/2^{d+1}$. The sum is less than 0.002 by a geometric series of ratio $2/2^{16}$.

For $f=17,257$ use $K=100000$. The checker sums $1/(2fk)$ for $1\le k\le K$ after excluding multiples of the listed odd primes through 97 other than 17 in the candidate $2fk+1$. No prime candidate can equal one of the test divisors since the only candidates at most 97 are 35 and 69. Rounding each retained term up in units of $10^{-12}$ gives upper bounds 0.098 and 0.005 respectively.

Above $K$ use the twelve primes $3,5,7,11,13,19,23,29,31,37,41,43$. Each forbids one class of $k$. By inclusion-exclusion and the Chinese remainder theorem, the count surviving in $(K,t]$ is at most $\rho(t-K)+4096$ with $\rho=\prod_p(1-1/p)<0.31$. Each intersection has rounding error at most one. Partial summation bounds the rest by

$$
\frac{0.31\log(f^6/(2K))+4096/K}{2f}.
$$

The logarithms are below 5 and 22 respectively, checked by lower Taylor sums for the exponential. The two totals for small bases are therefore below **0.146** and **0.020**. If 17 is absent from $F$, the entire first contribution is absent.

## 6. Closing the estimate

It remains to count $M$ and $q$. Select one immediate supplier $x$ in (3) for each of those targets $z$, avoiding 3 and 5. This is possible by the collision exclusion in §1, the two or more inputs to each merger, and the exclusion of Fermat inputs to $q$. Selected suppliers are distinct. The input 17 can cost at most $1/306$ since its pure row gives $z\ge307$. Every other selected supplier is at least 103. Indeed shared non-Fermat primes are at least 307, larger Fermat bases are at least 257, and unshared regular bases are either Pell recipients as in (4) or $1\bmod 2f$ for $f\ge17$. For 17, the first two candidates are composite. Always $z>x^2/3$ by (3), since a normalized label at least 5 is smaller than $x$. It follows that

$$
\sum_{z\in M\cup\{q\}}\frac1{z-1}
\le\frac1{306}+\sum_{\substack{x\ge103\\x\text{ odd}}}\frac3{x^2-1}
=\frac1{306}+\frac3{204}<0.019.
$$

Using $\log(p/(p-1))<1/(p-1)$, the six charges in (2) are $0.019+0.007+0.010+0.002+0.146+0.020=0.204$. Removing 0.146 leaves 0.058.

Finally $\prod_{j\ge0}(1+2^{-2^j})=2$ by the difference of squares identity, and $2=\sigma(N)/N<\prod_{p\in S}p/(p-1)$. Missing 3 or 5 from $F$ would require a non-Fermat log contribution exceeding $\log(5/4)>2/9$. Missing 17 would require more than $\log(17/16)>2/33$. Both are impossible by (2).

Since 17 is shared, at least one regular source sends an inactive factor 17. Its exponent is 16. If unshared, follow its path back to the start in $M$. The starting row cannot have label 3, since all successors through unshared targets would have exponent two, and cannot have label 5 by the appendix. The starting exponent is therefore at least 16. This proves $|F|\ge16$ from (1) and finishes the theorem.

**What remains.** A further consequence is that equality requires at least eleven Fermat primes besides $3,5,17,257,65537$. No finiteness assumption on Fermat primes was used. The estimates leave room when the first three occur together. The largest single allowance is for unshared outputs of $G_{17}(x)/17$. Removing the additive one everywhere would still leave all cases with slack. In those cases a source may split its active output and the column bound in §4 may disappear. An extension would need to control that splitting with the original integer valuations.

## Appendix. A descent for label 5

This replaces the imported rank and torsion data in [ES10](Square-numerator-P5-elliptic-collapse-2026-12-22-ES10.md) for the present proof. Suppose $G_5(t)=5Y^2$ with integer $t>1$. Put $U=t+1/t$, $V=5Y/t$, $s=(V-5)/(U-2)$. Then $V^2=5(U^2+U-1)$ and

$$
U=\frac{2s^2-10s+15}{s^2-5},\qquad
X=25-10s,\quad Z=-5(t-1/t)(s^2-5).
$$

Substitution gives $E: Z^2=X^3-25X^2+125X$ with $Z\ne0$. This is the translated model of ES10.

Use standard descent by the rational 2-isogeny [4]. On $E$ and the isogenous curve $E': Z^2=X^3+50X^2+125X$, the descent images consist of square classes among $\{1,5,-1,-5\}$. Both contain 1 and 5 from the identity and the point $(0,0)$. On $E$ negative $X$ is impossible. On $E'$ a negative class $b=-1$ or $-5$ requires coprime integers $u,v$ with

$$
w^2=b u^4+50u^2v^2+(125/b)v^4.
$$

For either $b$, testing $u,v\bmod32$ with at least one odd gives only $3,7,11,15,19,20,23,27,31$, all nonsquares. The image sizes are therefore 2 and 2, so $2^{\operatorname{rank}E}=2\cdot2/4=1$. Good reduction at 3 and 11 gives group orders 2 and 16 respectively. Injectivity on torsion of order prime to the reduction characteristic at these two places bounds the rational torsion order by 2. Hence $E(\mathbb Q)$ has no point with $Z\ne0$.

## Sources, scope and checks

1. Y. Bugeaud and P. Mihăilescu, [On the Nagell–Ljunggren equation](https://journals.msp.org/mscand/article/download/659/658), Theorem NL(i), for the pure square classification.
2. T. Nagell (1921), $X^2+X+1=3Y^n$, as recalled in [V. Patel, Theorem 4.1.1](https://wrap.warwick.ac.uk/id/eprint/95153/1/WRAP_Theses_Patel_2017.pdf). Only $X,Y>1$ and $n\ge4$ are used.
3. A. Bérczes, J.-H. Evertse and K. Győry, [Effective results for hyper- and superelliptic equations over number fields](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf), Publ. Math. Debrecen 82 (2013), 727–756, Theorem 2.3. The exponent estimate is unconditional and extremely large.
4. A. Dujella, [Elliptic curves over the rationals](https://web.math.pmf.unizg.hr/~duje/pdf/bilbao1folije.pdf), slides 18–20 on 2-isogeny descent.
5. Project context includes [Geometry of Mathematical Representations](../../geometry-of-representations/README.md), the [Joint](../../recursive-atg/Joint.pdf) and [Lifts](../../recursive-atg/Lifts.pdf) drafts, and the approach of counting through every threshold in the companion draft *Six rows and a return across scales*. No conjectural height input from that draft is used.

Run `python3 -B verify_CN25_20261222.py` with Python 3.10 or later and assertions enabled. Compare with the [expected output](Cancellation-network-2026-12-22-CN25.log). The checks cover finite congruences and identity tests, point counts, sample local inequalities, an abstract averaging network and the arithmetic constants. The abstract example is not a candidate odd perfect number. The checker does not verify the published theorems, the infinite reasoning, or general nonexistence.

One scalar per retained vertex suffices for a pass of the linear update, using one addition per incoming slot. The proof works simultaneously across thresholds by ordering the vertices. It does not bound the bit cost of discovering the graph or representing the original prime powers. A uniform contraction factor is not a proof-size or complexity-class result.
