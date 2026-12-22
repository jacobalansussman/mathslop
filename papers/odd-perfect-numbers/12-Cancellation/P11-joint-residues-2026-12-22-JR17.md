# Joint residue restrictions for two cyclic products and the square cofactor

JR17 · 22 December 2026 · Jacob A. Sussman’s odd-perfect-number project · AI-assisted research draft for independent review

## Result and scope

Assume $t>1$ is odd and $\Phi_{11}(t)=11y^2$ with $y$ integral. Use [PS16](P11-positive-conjugates-2026-12-22-PS16.md), including its descent inputs and square tests. No continued-fraction computation is needed here. Write $a=(t-1)/2=AUVW$ as there.

* Both sides of the reduced convergent $W/V$ have prime support in the same set of natural density $1/320$ among rational primes. Together they account for $VW>\sqrt a$, with full multiplicities.
* **Every prime dividing $y$** lies in a still smaller set of natural density $3/5120$. The prescribed residue of $t$ picks out a specific fourth-power test at each prime.
* In the [CK7](Composite-square-kernel-exponent-collapse-2026-12-22-CK7.md) singleton regular root case with $P=11$, the root prime must pass five independent quadratic tests in addition to being $1\bmod2640$. These tests retain a relative density $1/32$ in that progression.

These are necessary conditions. The densities refer to the explicit candidate sets, with no independence assumption on factors of any integer. There is no general odd-perfect-number exclusion or novelty or formal verification claim.

## 1. Inputs and a simultaneous cut lemma

Put $b=a+1$, let $\zeta$ be a primitive eleventh root and use indices modulo 11 up to sign. Here $r_j=\zeta^j+\zeta^{-j}$ and $u_j=(2+r_j)/(2-r_j)$. PS16 gives algebraic integers in the real cyclotomic field satisfying

$$
\delta_j^2=b^2+a^2u_j,\qquad B_j=(\delta_j+b)/2,\qquad Z_{ij}=(\delta_i+\delta_j)/2,
$$

where all $B_j$ and all $Z_{ij}$ for distinct classes are squares. The same orientation of the five conjugates must work throughout.

**Lemma.** For any odd prime $p$, color the nonzero classes modulo sign in $\mathbb F_p$ with two colors, both used. Suppose $g$ is even and rational valued on nonzero residues. If $g(i+j)=g(i-j)$ across every unlike-colored pair, then $g$ is constant on nonzero residues.

**Proof.** Extend $g$ by zero at 0. Write $f$ for the even indicator of one color, extended by zero. Multiplication by $f$ and additive convolution by $g$ commute on the space of odd complex functions. Indeed, on the basis $e_j-e_{-j}$ the commutator entries are
$(f(i)-f(j))(g(i-j)-g(i+j))$, all zero. Fourier transformation preserves the odd subspace, exchanges convolution with multiplication and changes multiplication to scaled convolution. Consequently

$$
(\widehat g(u)-\widehat g(v))(\widehat f(u-v)-\widehat f(u+v))=0 .
$$

For a rational-valued function $h$ and nonzero $x,y$, equality $\widehat h(x)=\widehat h(y)$ holds precisely when $x/y$ belongs to the multiplicative stabilizer $H_h$ of $h$. Indeed the difference gives a rational polynomial of degree at most $p-1$ vanishing at a primitive $p$th root. Its constant coefficient is zero, so divisibility by $1+X+\cdots+X^{p-1}$ forces identical coefficients.

If both functions are nonconstant off zero, both stabilizers are proper and contain $\{\pm1\}$. For $z=u/v$ ranging over the $p-3$ nonzero residues other than $\pm1$, either $z\in H_g$ or $(z-1)/(z+1)\in H_f$. This fractional linear map permutes that domain. Each alternative covers at most $(p-1)/2-2$ points, giving at most $p-5$, a contradiction. This proves the lemma. Complex Fourier analysis here proves a finite equality of ordinary rational labels. No modular valuation is replaced by a complex rank.

## 2. The denominator and numerator of the convergent

Fix $\ell\mid VW$. By PS16, $\ell\equiv1\bmod4$ and $\ell\equiv\pm1\bmod11$. At a fixed prime over $\ell$, at least one $\delta_i$ reduces to $-b$. Since $B_i/a^2=u_i/(2(\delta_i-b))$ is a local unit square there, $-u_i$ is a square in the residue field. But

$$
-u_i=\left((\zeta^i+1)/(\zeta^i-1)\right)^2.
$$

If $\ell\equiv-1\bmod11$ the nonzero square root displayed is negated by Frobenius and neither root lies in $\mathbb F_\ell$. Thus $\ell\equiv1\bmod44$.

Use the quadratic character $\chi$ of $\mathbb F_\ell$ and take $\zeta$ in this field. For opposite signs, say $\delta_i\equiv-b$, $\delta_j\equiv b$, the local unit square $Z_{ij}/a^2$ reduces to $(u_j-u_i)/4$ because $b\equiv1$. This division retains precisely the full valuation $2v_\ell(a)$, also for repeated prime powers. Each $2-r_i=-(\zeta^{i/2}-\zeta^{-i/2})^2$ is a square, with half indices taken modulo 11. Factoring $r_j-r_i$ therefore gives

$$
g(j+i)=g(j-i),\qquad g(k)=\chi(\zeta^{k/2}-\zeta^{-k/2}).
$$

Indeed the product of the two differences inside the characters equals $r_j-r_i$. The coloring is mixed, and $g$ is even. The lemma forces all five values equal. In particular, writing

$$
L_k(z)=(1-z^k)/(1-z),
$$

all $L_k(\zeta)$ are squares, since powers of $\zeta$ are squares. Define the candidate set by $\ell\equiv1\bmod44$ and these ratio tests for $2\le k\le5$. Reflection gives the others and changing the primitive root preserves the condition. Finally $VW>A^5U\ge AU$ by PS16, giving $VW>\sqrt a$. No unrestricted product of shared primes occurs in this lower bound.

## 3. Recursing at a vanishing conjugate

Let $\ell\mid y$. It is odd and different from 11 since $t\equiv1\bmod11$ and $v_{11}(\Phi_{11}(t))=1$ by binomial expansion. The residue $z=t\bmod\ell$ has order 11. Reduce at the prime with $\zeta\mapsto z$. Then $\delta_1=0$ in the residue field and, for $2\le j\le9$,

$$
\delta_j^2=\frac{(1-z^{1+j})(1-z^{1-j})}{(1-z^j)(1-z^{-j})}\ne0.
$$

First, $B_1=(1+z)/4$ is square. With $g(k)=\chi(z^{k/2}-z^{-k/2})$ as above, the square identity gives $g(j+1)=g(j-1)$ even before knowing that $g$ is even. This follows by writing $1-z^k=-z^{k/2}(z^{k/2}-z^{-k/2})$ and cancelling the common sign from the reflected indices. Hence $g(1)=g(3)=\cdots=g(9)=\chi(-1)g(2)$. Yet $g(2)/g(1)=\chi(1+z)=1$ by $B_1$. Thus $\ell\equiv1\bmod44$.

Second, each $\delta_j/2=Z_{1j}$ is square. This extra layer makes $\delta_j^2$ four times a fourth power. Write $\psi(x)=x^{(\ell-1)/4}$, $\epsilon=\psi(-1)=\chi(2)$ by the supplementary law for 2 at $\ell\equiv1\bmod4$, and $h_j=\psi(L_j(z))$. Reflection gives $h_{11-j}=\epsilon h_j$. Applying $\psi$ to the displayed identity gives

$$
h_{j+1}h_{j-1}=\epsilon h_j^2,\qquad h_1=1,\quad h_{10}=\epsilon .
$$

The successive ratios alternate by a factor $\epsilon$. Thus $h_{10}=h_2^9\epsilon^{36}=h_2$ and

$$
\boxed{\psi(L_k(t))=\epsilon^{k(k-1)/2}\quad(1\le k\le10).}
$$

This restriction is imposed at every divisor prime, with no squarefree assumption on $y$. It does not assert higher-power lifting. For a prime-only necessary condition, allow any primitive eleventh root in the box. This defines the second candidate set.

## 4. The input prime in CK7

In the stated branch at least one of $t=r,r^{11}$ works with $r$ prime. Then $r\equiv1\bmod2640$ since $t\equiv1\bmod2640$ and 11 is coprime to $\varphi(2640)=640$. Reduce at $r$ using a primitive 44th root $\xi$ and $\zeta=\xi^4$. Write $s_j=(\xi^{11-2j}+\xi^{-(11-2j)})/2$, the reductions of $\sin(j\pi/11)$. As $t=0$ locally we get $\delta_j=\pm1/(2s_j)$ and $B_j=(s_j\pm1)/(4s_j)$. Both $1\pm s_j$ are nonzero squares by the identity $(\cos(j\pi/22)\pm\sin(j\pi/22))^2=1\pm s_j$, expressed in powers of $\xi$. Since $-1$ is square, every $s_j$ must be square. The same argument works for any prime $1\bmod44$ dividing $t$.

## 5. Counting the candidate primes

We use the standard Kummer degree theorem over a field containing the required roots of unity and the Chebotarev density theorem (density of a union of Frobenius conjugacy classes equals its fraction of the Galois group). The following independence check is specific to the present constants.

Over $F=\mathbb Q(\zeta_{44})$ and even over $F'=\mathbb Q(\zeta_{2640})$, the five sine squareclasses are independent. Indeed 5281 is prime and $1\bmod2640$. Reducing $\xi$ to 1623 gives sine residues $819,161,2959,195,600$, only the first nonsquare. Conjugating permutes the exceptional position transitively, with signs irrelevant as $-1$ is square. Every such reduction extends to $F'$ because 5281 splits completely. No nonempty product can be square. Thus the five simultaneous square tests retain exactly $1/32$ of split primes of $F'$, since the field obtained by adjoining these square roots is Galois over the rationals (the sine list is stable up to signs). The four ratios $L_2,\dots,L_5$ at $\zeta$ differ from $s_k/s_1$ by squares in $F$, so these four squareclasses are independent too. The first candidate set therefore has density $1/(20\cdot16)=1/320$.

For the second set adjoin fourth roots of those four ratios to $F$. Their independent squareclasses give degree $4^4$: a fourth-power relation first has all exponents even, then halving gives a square relation since $-1$ is square. Also adjoin $\sqrt{\mathrm i}$ with $\mathrm i=\xi^{11}$. This doubles the degree. Indeed $\mathrm i$ is nonsquare in $F$ (a primitive eighth root would enlarge $F$), but is square at all the reductions over 5281. Its class is therefore independent of the four ratios. The quadratic subfields of the fourth-root extension correspond exactly to the nonempty products of their squareclasses, by its group $(\mathbb Z/4)^4$.

The combined extension is Galois over the rationals. Under a change $\zeta\mapsto\zeta^s$ the ratios transform by $L_{sk}/L_s$ with nonzero indices reduced modulo 11. Reflection introduces only $-1$ and powers of $\zeta$, whose fourth roots are available. At primes splitting in $F$, Frobenius over $F$ thus has $2\cdot4^4$ equally weighted group elements, labeled by $\epsilon$ (the action on $\sqrt{\mathrm i}$) and the four quartic characters. Indeed $\mathrm i^{(\ell-1)/2}=(-1)^{(\ell-1)/4}$. The candidate condition is conjugacy invariant because we allow any primitive root and the required values are real signs.

For $\epsilon=1$ just one vector works. For $\epsilon=-1$ the allowed sign exponents modulo two are

$$
(E([sk])-E(s))_{k=2}^5,\qquad E(n)=n(n-1)/2,\quad 1\le s\le10,
$$

where brackets mean least positive residue modulo 11. This merely expresses the required values in all choices of generator. There are five distinct vectors, as checked by enumeration. Thus the density among rational primes is

$$
\frac{1+5}{20\cdot2\cdot4^4}=\frac3{5120}.
$$

## 6. Tests and limitations

Run `python3 -B verify_P11_JR17_20261222.py` with Python 3.10+ and assertions enabled. The standard-library checker enumerates small cuts and the quartic recurrence, verifies the independence witness, and gives a **local counterexample to a residue-only exclusion**. At $\ell=419189$, $t=87104$ modulo $\ell$, the five residues $(0,119199,102839,143526,70042)$ satisfy the square equations and all 15 pair and anchor tests. This uses only one residue field. It is not an integer solution. The checker does not prove the number-field inputs or density theorems.

The methodological transfer from [Layers](../../recursive-atg/Layers.pdf) is to keep the common constraints, then test the individual increments again after a projection. Here the second pass uses fourth powers at a zero conjugate. The odd-function space has dimension $(p-1)/2$ and the commutator has quadratic size, avoiding enumeration of sign cuts in the proof. The small checks enumerate cuts exponentially only for regression. The two-element recurrence after the first ratio is fixed costs linear time in the index range. No uniform bound on the full transfer network, complexity-class assumption, or efficiency claim for factoring is used.

The missing step is a joint obstruction across primes, for example showing that the actual normalized value cannot be supported solely on primes passing its prescribed tests. Positive density alone gives no such obstruction. The continued-fraction tail remains open.
