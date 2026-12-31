# A uniform root bound for monomial remainders at squarefree cyclotomic polynomials

**Jacob Sussman** · AI-assisted proof draft for review

The estimate in [CofactorSize](CofactorSize.md) weakens when a squarefree order has many prime factors. We give an asymptotic bound with an absolute constant. It implies that **only finitely many auxiliary orders can meet the two real sign conditions in that note with an integer base at least three**. No upper cutoff for this finite set is computed here.

The root estimate uses a fourth moment theorem for reduced residue counts, together with a weighted interpolation argument. The application to odd perfect numbers separately assumes the previous path and height inputs. Finiteness of auxiliary orders does not imply finiteness of odd perfect numbers.

## 1. Statements

Write $m>1$ for an odd squarefree integer, $P$ for its largest prime factor, and put
$$
  A(z)=\Phi_m(z),\quad t=\varphi(m),\quad
  R(z)=z^k\bmod A(z),\quad 0\le k<m,\quad L=\deg R,\quad
  J=t-L,\quad K=t/J .
$$
Use the usual remainder of degree less than $t$. Write $B=\max(\{2\}\cup\{|\beta|:R(\beta)=0\})$, and use natural logarithms. Set
$$
  \tau=1-e^{-\gamma}(3-2\log 2),\qquad
  c_*=\tfrac14\tau\,12^{6/5}(6\pi)^{1/5}<0.834,                         \tag{1}
$$
where $\gamma$ is Euler's constant.

**Theorem 1.** As $P\to\infty$,
$$
                \frac Jt\log B\le c_*+o(1)                              \tag{2}
$$
uniformly in the other data. In particular there is no upper bound assumed on the number of prime factors of $m$.

**Corollary 2.** There are only finitely many triples $(m,k,S)$ with $S$ an integer at least 3 such that, for some signs $\epsilon,\sigma$ and $Q=A(\epsilon S)$,
$$
       A(\epsilon y)/Q+\sigma R(\epsilon y)>0\quad(y>1),\qquad
       \sigma R(\epsilon y)<0\quad\text{for all sufficiently large }y.    \tag{3}
$$

**Proof of the corollary.** For $y=B(1+\delta)$ with $\delta>0$, the eventual sign already holds. Put $H=\|R\|_1$, the sum of absolute coefficients. As in [CofactorSize, Section 4](CofactorSize.md#4-a-harmonic-estimate), $\log H\le12\sqrt m$, and
$$
 |R(\epsilon y)|\ge y^L H^{-2/\delta}.
$$
Indeed $\log H-\log|z^L R(1/z)|$ is nonnegative harmonic on $|z|<1/B$ with value at zero at most $\log H$ since the leading coefficient of $R$ is a nonzero integer. Use Harnack's inequality at $\epsilon/y$. The bounds $S^t/2\le Q$ and $A(\epsilon y)\le4y^t$ follow from the cyclotomic product. Therefore
$$
     \log S<\frac Jt\log B+\delta+\frac{\log 8}t+
                         \frac{24\sqrt m}{\delta t}.
$$
Since $m/t=O(\log P)$ by Mertens' theorem, $\sqrt m/t\to0$. Taking $\delta=(\sqrt m/t)^{1/2}$ contradicts $\log 3>c_*$ as $P\to\infty$. Bounded $P$ leaves finitely many squarefree $m$ and $k$, and the displayed bound with $\delta=1$ bounds $S$ for each. $\square$

**Plan of the proof of Theorem 1.** A rotation argument handles $K<P-1$. Otherwise we find a monic polynomial $W$ of degree $J$ that makes the partial fractions of $RW/A$ small. We allow the zeros of $W$ to have a continuous distribution, bound the optimization problem by duality, and replace the distribution by $J$ points. An essential saving comes from the exact variance at a scale where the fourth moment equals three times the squared variance up to an additive error small compared with the square of the mean count.

## 2. Large gaps and interpolation

Write $m=Pn$, $d=\varphi(n)$, so $t=(P-1)d$. If $J>d$, let $\omega$ be a primitive $P$-th root. The polynomial
$$
                        R(\omega z)-\omega^kR(z)
$$
vanishes at the $t-d$ primitive $m$-th roots $\xi$ for which $\omega\xi$ is still primitive. Its degree is smaller, so it vanishes identically. Hence
$$
   R(z)=z^aR_0(z^P),\qquad a=k\bmod P\in[0,P-1],\qquad
   R_0=z^{(k-a)/P}\bmod\Phi_n .
$$
Indeed $\deg R_0<d$ and evaluation on the $P$-th powers of primitive roots gives the identity. With $J_0=d-\deg R_0$ we have $J=PJ_0-d-a$.

For $n=1$ or a monomial $R_0$ there are no nonzero roots. Otherwise, for any root $\beta$ of $R$ with $|\beta|>1$, the volume estimate of [CofactorSize, Section 2](CofactorSize.md#2-a-volume-estimate) gives
$$
 \frac{J}{t}\log|\beta|
 \le\frac1{P-1}\frac{J_0}d\log M(R_0)
 \le\frac{1}{P-1}\left(\log\Delta_n+\frac1{2\mathrm e}\right),\qquad
 \Delta_n^2=\prod_{p\mid n}(1-1/p)p^{1/(p-1)} .
$$
Here $M$ is multiplicative Mahler measure and $|\beta|^P\le M(R_0)$ by integrality. The cited determinant argument only uses $|R_0(\xi)|=1$ at primitive $n$-th roots and degree below $d$. For clarity, the matrix of their evaluations on $1,z,\ldots,z^{d-1}$ divided by $\sqrt d$ has determinant of magnitude $\Delta_n^{-d}$ by the cyclotomic discriminant formula. The $J_0$ coefficient columns of $z^i R_0$, $0\le i<J_0$, have volume at least $M(R_0)^{J_0}$ by Gram–Schmidt and Jensen's formula. Each residual represents $R_0$ times a monic polynomial. Complete the columns by an orthonormal basis of their orthogonal complement and apply the evaluation matrix. The first $J_0$ images have norm one and the sum of squares of the other norms is at most $d$. Hadamard gives the bound since $-u\log u\le1/\mathrm e$ on $[0,1]$. Each factor of $\Delta_n^2$ is below two, and $n$ has at most $(P-1)/2$ prime factors. Thus this case satisfies (2), including the floor of 2 in $B$.

Suppose henceforth $K\ge P-1$. Write $C=(1-z^m)/A$. For any monic $W$ of degree $J$, the polynomial part of $RW/A$ is the leading coefficient of $R$, a nonzero integer. At a zero $\beta$ of $R$ outside the unit disk, partial fractions give
$$
   |\beta|-1\le\sum_{\xi\ \mathrm{primitive}}\frac{|W(\xi)|}{|A'(\xi)|}
                  \le \frac tm\,\|CW\|_\infty,                         \tag{4}
$$
using $|R(\xi)|=1$, $|C(\xi)|=m/|A'(\xi)|$. All unqualified primitive roots now have order $m$, and the supremum is on the unit circle. It suffices to attain $\log\|CW\|_\infty\le(c_*+o(1))K$, since $K\to\infty$.

## 3. Two variance formulas

Work on $\mathbb T=\mathbb R/\mathbb Z$ with probability Lebesgue measure. Write $\mu$ for the sum of point masses at $a/m$ for the reduced residues $a$ modulo $m$. For $r>0$ let
$$
   P_r(x)=\sum_{k\in\mathbb Z}e^{-r|k|}e^{2\pi ikx},\qquad
   U_r(x)=-\log |1-e^{-r+2\pi ix}|,\qquad g_r=P_r*\mu-t .
$$
Here $P_r$ denotes the Poisson kernel, while $P$ without subscript is still the largest prime. Let $D_\ell(x)$ count reduced points on a centered interval of length $\ell$ about $x$, minus $t\ell$. Use periodic copies for $\ell>1$ and half-open intervals. Endpoint conventions do not affect integrals.

For $d\mid m$ set $a_d=\prod_{p\mid d}p(p-2)$. The elementary Ramanujan sum formula gives
$$
      |\widehat\mu(k)|^2=\sum_{d\mid\gcd(k,m)}a_d
$$
by multiplying the local squares $1$ or $(p-1)^2$. Take a random divisor $D$ of $m$ with probabilities $a_d/(dt)$, which sum to one. Parseval gives the exact identities
$$
 \frac rt\|g_r\|_2^2=\mathbb E\frac{2Dr}{\exp(2Dr)-1},\qquad
 \frac1{t\ell}\|D_\ell\|_2^2
     =\mathbb E\frac{\{D\ell\}(1-\{D\ell\})}{D\ell}.                      \tag{5}
$$
Indeed the sums over nonzero frequencies divisible by $d$ are respectively $2/(\exp(2dr)-1)$ and $\{d\ell\}(1-\{d\ell\})/d^2$. The latter follows by Parseval for an interval of length $\{d\ell\}$. Both expectations are at most one.

**Tail estimate.** Both expectations in (5) are at most $\tau+o(1)$ when respectively $mr$ or $m\ell$ is at least $P^2/(\log P)^8$. To prove this, $m/D$ includes primes $p\mid m$ independently with probabilities $1/(p-1)$. It is bounded in a coupling by $Y$ formed the same way from all odd primes up to $P$. Put $X=P^2/(\log P)^{10}$. On $Y\le X$ the arguments $Dr$ or $D\ell$ are at least $(\log P)^2$. Thus it suffices to prove $\Pr(Y>X)\to\tau$.

Let $w(n)=\prod_{p\mid n}(p-2)^{-1}$ on odd squarefree integers, zero otherwise. We have
$$
 H(x)=\sum_{n\le x}w(n)=c\log x+O(1),\qquad
 c=\tfrac12\prod_{p\ge3}(1+1/(p-2))(1-1/p),
$$
where products indexed by $p$ are over primes. Indeed write $w$ as the Dirichlet convolution of $n\mapsto1/n$ and $u$. At odd primes $u(p)=2/(p(p-2))$, $u(p^2)=-1/(p(p-2))$, with higher powers absent. At 2 the only nonconstant term is $u(2)=-1/2$. Thus $\sum|u(n)|(1+\log n)<\infty$, and summing the harmonic series gives the formula.

The normalizing factor for $Y$ is $\prod_{3\le p\le P}(1+1/(p-2))\sim c e^\gamma\log P$ by Mertens' product theorem. Since $X<P^2$, the unnormalized weight for $Y\le X$ is
$$
         H(X)-\sum_{P<p\le X}\frac{H(X/p)}{p-2}
           \sim c\log P\left(2-\int_1^2\frac{2-v}{v}\,dv\right)
           = c\log P\,(3-2\log 2).
$$
Here an integer up to $X$ has at most one prime above $P$. For the asymptotic, the $O(1)$ terms in $H(X/p)$ contribute $O(1)$, replacing $1/(p-2)$ by $1/p$ costs $O(\log P/P)$, and the measures of weights $1/p$ at $\log p/\log P$ on $(1,2]$ tend weakly to $dv/v$ by Mertens' sum theorem. Equivalently, for fixed $1\le a<b\le 2$ take logarithms of the ratio of Mertens products at $P^b,P^a$. The sum of $1/p$ over the intervening primes is $\log(b/a)+o(1)$ since the sum of $1/p^2$ there tends to zero. The integrand before weighting is $(\log X/\log P-v)_+$. This proves the tail estimate.

## 4. Fourth moments and smoothing

We use Montgomery and Soundararajan, [*Primes in short intervals*](https://arxiv.org/pdf/math/0409258), equations (11) and (15), Theorem 1 with moment order four. This is the unconditional estimate about **reduced residues**. We do not use a prime tuple conjecture or the conditional assertion about counts of primes. For integer $h\ge1$ it gives
$$
    \|D_{h/m}\|_4^4
       =3\|D_{h/m}\|_2^4+
          O\!\left(h^{2-1/28}(m/t)^{14}\right).                         \tag{6}
$$
Indeed random translation of an interval of this length gives the same count distribution as a uniform residue shift of $h$ consecutive integers. The paper's normalized $V_4$ error carries exponent $2^4+4/2=18$ on $m/t$, and conversion to an average central moment multiplies by $(t/m)^4$.

Uniformly for $m\ell\ge P^{1/4}$, rounding $m\ell$ down changes $D_\ell$ by a bounded amount pointwise. Since $m/t=O(\log P)$, the error in (6) divided by $(ht/m)^2$ tends to zero uniformly. Consequently
$$
      \|D_\ell\|_4\le3^{1/4}\|D_\ell\|_2+o(\sqrt{t\ell}).               \tag{7}
$$

Let $s_1=P^{1/2}/m$, $s_0=P^2/(m(\log P)^4)$. We claim
$$
 \begin{aligned}
  \|g_r\|_2 &\le (\sqrt{\tau'}+o(1))\sqrt{t/r},\\
  \|g_r\|_4 &\le (3^{1/4}\sqrt{\pi/2}\sqrt{\tau'}+o(1))\sqrt{t/r},
 \end{aligned}                                                         \tag{8}
$$
with $\tau'=1$ for $r\ge s_1$ and the stronger $\tau'=\tau$ for $r\ge s_0$, uniformly. The first line is (5). For the second, $P_r$ is the periodization of $Q_r(x)=2r/(r^2+4\pi^2x^2)$ on the line. By writing the decreasing kernel as a mixture of centered intervals and applying Minkowski,
$$
     \|g_r\|_4\le\int_0^\infty(-Q'_r(x))\|D_{2x}\|_4\,dx,\qquad
     \int_0^\infty(-Q'_r(x))\sqrt{2x}\,dx=\sqrt{\pi/(2r)}.
$$
The prime on $Q_r$ denotes the spatial derivative. The integral follows by integration by parts and $u=2\pi x/r$.

For $2mx<P^{1/4}$ the crude bound $\|D_{2x}\|_4\le 1+4mx$ gives a negligible contribution. In detail, the integral of $-Q'_r$ up to $x_0=P^{1/4}/(2m)$ is $O(x_0^2/r^3)$, so the normalized contribution is $O(P^{1/4}x_0^2/(r^{5/2}\sqrt t))=o(1)$ already at $r=s_1$. For the rest use (7) and (5). When $r\ge s_0$, the range $2mx<P^2/(\log P)^8$ has $x/r=O((\log P)^{-4})$. Its remaining contribution is negligible after scaling $x$ by $r$, since the displayed integral with $\sqrt{2x}$ converges. Everywhere else the stronger variance bound applies. This proves (8).

## 5. A dual bound uniform in the test measure

Set $b=1/m$. For any probability measure $\nu$ on $\mathbb T$, define
$$
       h=\sup_x(U_b*\nu)(x),\qquad v_s=P_{s+b}*\nu-1,\qquad
       I=\int (U_{2b}*\mu)\,d\nu .
$$
Here $h\ge0$ since $U_b$ has mean zero. We will prove, uniformly in $\nu$,
$$
    I\le A_0\sqrt{th}+o(K+Jh),\qquad
          A_0=\sqrt\tau\,12^{3/5}(6\pi)^{1/10}.                         \tag{9}
$$
The subscript on $A_0$ distinguishes this constant from $\Phi_m$.

Since the nonconstant Fourier coefficients of $U_r$ are $e^{-r|k|}/(2|k|)$,
$$
     I=\int_0^\infty\langle g_{s+b},v_s\rangle\,ds,\qquad
     \int_0^\infty\|v_s\|_2^2\,ds=\int(U_{2b}*\nu)\,d\nu\le h .
$$
These follow by termwise integration, justified by $b>0$. The inequality also follows from $U_{2b}=P_b*U_b$. Further,
$$
       \|v_s\|_1\le \min(2,4h/(\pi s)).                                  \tag{10}
$$
Indeed $v_s=-2(\partial_s P_s)*(U_b*\nu-h)$ and $\|U_b*\nu-h\|_1=h$. The bound $\|\partial_sP_s\|_1\le2/(\pi s)$ follows by taking the absolute integral of the scale derivative of $Q_s$ on the real line. The bound 2 follows from positivity and mass one.

For $s<s_1$ we use $\|g_{s+b}\|_\infty=O(m)$ since the sum over all grid points of $P_{s+b}$ is bounded by $m(1+2\sum_{k\ge1}e^{-k})$ by Fourier expansion. Thus this range costs $O(\sqrt P)=o(K)$.

For larger $s$, Hölder and interpolation give
$$
 |\langle g_{s+b},v_s\rangle|
 \le \|g_{s+b}\|_2^{3/5}\|g_{s+b}\|_4^{2/5}
                    \|v_s\|_1^{1/5}\|v_s\|_2^{4/5}.
$$
The conjugate exponents are $5/2$ and $5/3$. On $s_1\le s<s_0$ use (8) with $\tau'=1$, (10) with 2, and Hölder in $s$ with exponents $5/3,5/2$. This costs
$$
   O\big(\sqrt t\,s_0^{1/10}h^{2/5}\big)=o(K+Jh).
$$
Indeed dividing by $K$ gives $O((ts_0/K^2)^{1/10}(Jh/K)^{2/5})$ and $ts_0/K^2\to0$ since $K\ge P-1$.

On $s\ge s_0$ the first two factors contribute at most
$$
       (\sqrt\tau\,3^{1/10}(\pi/2)^{1/5}+o(1))\sqrt{t/s}.
$$
For $h>0$, a final application of Hölder gives
$$
 \begin{aligned}
 &\int_0^\infty s^{-1/2}\min(2,4h/(\pi s))^{1/5}\|v_s\|_2^{4/5}\,ds\\
 &\quad\le h^{2/5}\left(\int_0^\infty s^{-5/6}
                         \min(2,4h/(\pi s))^{1/3}\,ds\right)^{3/5}
      =12^{3/5}(8/\pi)^{1/10}\sqrt h.
 \end{aligned}
$$
Split the integral at $2h/\pi$. When $h=0$ the energy vanishes. Multiplication proves (9), since $\sqrt{th}=\sqrt{KJh}\le(K+Jh)/2$.

## 6. From a measure to a monic polynomial

Fix $0<\delta<1$. For positive measures $\lambda$ of mass $(1-\delta)J$ and probability measures $\nu$, apply the compact convex minimax theorem to the continuous pairing of $U_{2b}*\mu-U_b*\lambda$ with $\nu$ (affine in each argument). The spaces are weakly compact, and both kernels are continuous. We obtain
$$
   \min_\lambda \sup_x (U_{2b}*\mu-U_b*\lambda)(x)
       =\sup_\nu \big(I-(1-\delta)Jh\big)
       \le\left(\frac{A_0^2}{4(1-\delta)}+o(1)\right)K .                \tag{11}
$$
For fixed $\nu$ the minimizing measure puts all its mass at a maximizer of $U_b*\nu$, by evenness. The last inequality maximizes the quadratic in $\sqrt{Jh/K}$ given by (9), absorbing a uniform $o(1)$ into the negative quadratic coefficient.

Add $\delta J$ times probability Lebesgue measure to a minimizing $\lambda$ to obtain a measure $\lambda_1$ of mass $J$. Its potential is unchanged. Split it in circular order into $J$ pieces of mass one, splitting atoms if necessary. Each supporting interval has length at most $l=\min(1,1/(\delta J))$ since the measure dominates $\delta J\,dx$. Let $x_i$ be the barycenter of each piece in a linear lift of its interval. Then uniformly in $x$,
$$
     \left|\sum_{i=1}^J U_b(x-x_i)-(U_b*\lambda_1)(x)\right|
                 =O(1+\log(1+l/b))=o(K).                               \tag{12}
$$
To see this, intervals at distance at most $l$ from $x$ lie within distance $2l$. Their combined error is bounded by the total variation there since the intervals have disjoint interiors. This is $O(\log(1+l/b))$ by the explicit kernel, monotone up to distance $1/2$ and with absolute derivative $O(1/(b+\operatorname{dist}(x,\mathbb Z)))$ in the difference variable. On other intervals of length $l_i$ and distance $d_i>l$ the barycenter cancels the first derivative. The error is $O(l_i^2/d_i^2)$ by differentiating twice, summing to $O(1)$ by comparison with $l\int_l^\infty u^{-2}\,du$. Finally $l/b\le m/(\delta J)=O_\delta(K\log P)$ and $K\ge P-1$.

Put
$$
                 W(z)=\prod_{i=1}^J(z-e^{-b+2\pi ix_i}).
$$
For $z=e^{2\pi ix}$ we have $\log|W(z)|=-\sum_i U_b(x-x_i)$. Also
$$
       \log|C(z)|\le 1+\log 2+(U_{2b}*\mu)(x).
$$
Indeed for each unit root $w$ of $C$ one has $|z-w|\le e^b|e^{-2b}z-w|$ by squaring. Their product costs at most $e^{bm}=\mathrm e$, and $C(e^{-2b}z)=(1-e^{-2bm}z^m)/A(e^{-2b}z)$. By (11) and (12),
$$
         \limsup_{P\to\infty}\frac1K\log\|CW\|_\infty
                      \le\frac{A_0^2}{4(1-\delta)} .
$$
Apply (4) and then let $\delta\downarrow0$. Since $A_0^2/4=c_*$, this proves Theorem 1. $\square$

## 7. Conditional implication and limitations

In the second alternative of [BoundedBase, Theorem 1](BoundedBase.md#1-conditional-theorem), use its common choice of $g$. Denote the varying prime in that alternative by $p_0$ to avoid confusion with $P$ in this note. Under the same hypotheses and inputs, one may sharpen that alternative by requiring
$$
       (m,k,S)\in\mathcal F,\quad S=r^{aD},\quad
       D=(\text{odd part of }e)/m,\quad q=\Phi_{ep_0}(r^a),
$$
where $\mathcal F$ is the **absolute finite set** of Corollary 2 and $k$ is the remainder exponent for an additional supplier. Indeed the argument by countersequence there gives (3) for each such label by [CofactorSize, Section 1](CofactorSize.md#1-statement). Thus $m,r,a,D,e,Q$ in this alternative belong to finite sets independent of the fixed exponent threshold $\epsilon$ in BoundedBase. Here $4\nmid e$, so $e$ is either $mD$ or $2mD$. The original cutoffs in $N$ and the other parameters of the countersequence argument may still depend on $\epsilon$.

The rational logarithmic frame input [(F)](Jets.md#2-the-exact-height-input), its [external formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79), the [path construction](OrderTransfer.md#2-how-the-polynomial-identities-arise) and the subsequent deductions are not verified by this argument. They play no role in Theorem 1 or Corollary 2.

We do not know whether any member of $\mathcal F$ meets all the remaining requirements. The estimates above have asymptotic error terms and give no practical enumeration. Moreover $p_0$ is still free to grow even if the triple is fixed. The result leaves the possible split construction, bounded-exponent suppliers, a largest prime of exponent one, and the absence of any prime of fixed positive power size outside its scope.

## 8. Checks and references

The [checker](source/FiniteOrders-source/verify.mjs) uses fixed-point integer bounds for the constant in (1). It bounds $\gamma$ between $H_N-\log N-1/N$ and $H_N-\log N$ for $N=10^6$, here with $H_N$ the harmonic sum. These bounds follow by comparison with the integral of $1/x$. It uses the positive series for $2\operatorname{arctanh}(1/d)$ with a geometric tail, the alternating series for the exponential, and $\pi<22/7$. The test of $c_*<0.834$ raises the inequality to the fifth power.

Run `node verify.mjs`. The Node run also checked the interval variance in (5) directly for all grid lengths $h/m$, $1\le h\le m$, at $m=3,15,21,35,105,165,385,1155$, and the Ramanujan squares for the same frequencies, 1,884 of each. For the interval identity, if $u_d=h\bmod(m/d)$, multiplying the variance by $m^3$ gives $m\sum_{d\mid m}a_du_d(m/d-u_d)$. All these integer calculations fit below $2^{53}$ since $m\le1155$ and the squared deviations after scaling sum to at most $m^5$. Among 16,718 remainders at odd squarefree composite orders through 385, the direct rotation and degree identities were checked for all 14,468 cases with $J>d$, including monomials. The tests are separate from the analytical estimates and do not formally verify the proof.

* H. L. Montgomery and K. Soundararajan, [*Primes in short intervals*](https://arxiv.org/abs/math/0409258), especially pp. 3–4 of the preprint, equations (11) and (15).
* For the two classical prime estimates in Section 3 see T. Tao, [*Mertens' theorems*](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/).

## 9. Uniform bounds for two generations of suppliers

The finite set of Corollary 2 controls the first labels in one case of [BoundedBase](BoundedBase.md). It does not directly control the degree used to put the divisibility paths in a single variable. A bound on a cyclotomic subfield removes that dependence for one more generation.

**Conditional corollary.** Use the conditional setup, inputs and notation of [GapField, Section 1](GapField.md#1-statement-and-inputs), writing $p_0$ for the varying prime in $a_r+1=gap_0$. There are absolute constants $M,\rho>0$ and a finite list of rational polynomials as follows. For each $\epsilon>0$ adjust the cutoffs in GapField as needed. One can choose the common $g$ there so that either the possible split exception holds, or the following conclusions hold in addition to the nonsplit conclusions of GapField. Let $x\ne r$ be any other supplier of $q$.

* We have $a_q,a_x\le M$ and $0<q-x<q^{1-\rho}$.
* Every supplier $y$ of $x$ satisfies $y\ge q^\rho$. Its order modulo $x$ is at most $M$. There is a positive integer $v\le M$ such that $q,x$ and all these $y$ are values of polynomials from the finite list at the common argument $r^{\lfloor Dap_0/v\rfloor}$, with $D$ as in Section 7. The integer $v$ may depend on $x$.

The constants $M,\rho$ and the list are independent of $\epsilon$. No bound for $a_y$ independent of $\epsilon$ is asserted.

**Lemma.** Let $K_1$ be a number field, $c\in K_1^\times$, and suppose $\theta^b=c$, $[K_1(\theta):K_1]=b$. Let $\mathcal C$ be the union of cyclotomic fields and $L_1=K_1(\theta)\cap K_1\mathcal C$. Put $v=[L_1:K_1]$, $d=|\mu(K_1)|$ where $\mu(K_1)$ is the group of roots of unity. Then
$$
           v\mid b,\qquad L_1=K_1(\theta^{b/v}),\qquad c^d\in K_1^{\times v}.
$$

**Proof.** The extension $K_1\mathcal C(\theta)/K_1\mathcal C$ is Galois, with group a subgroup of $\mu_b$ acting on $\theta$. If its order is $j$, then $j\mid b$ and $\theta^j\in L_1$. In the power basis of $K_1(\theta)$ over $K_1$ group exponents modulo $j$. Independence of $1,\ldots,\theta^{j-1}$ over $K_1\mathcal C$ shows that each element of $L_1$ belongs to $K_1(\theta^j)$. Thus $v=b/j$ and $\beta=\theta^j$ has minimal polynomial $z^v-c$ over $K_1$.

As $L_1/K_1$ is abelian it is normal, so $\mu_v\subset L_1$. For $s\in\operatorname{Gal}(L_1/K_1)$ put $\xi_s=s(\beta)/\beta$ and let $\chi_s$ represent the exponent of its action on $\mu_v$. Commutativity gives
$$
             \xi_u^{\chi_s-1}=\xi_s^{\chi_u-1}\qquad\text{for all }u,s .
$$
Consequently $\beta^{\chi_s-1}/\xi_s$ is fixed by every $u$, and its $v$-th power is $c^{\chi_s-1}$. The gcd of $v$ and all $\chi_s-1$ equals the number of elements of $\mu_v$ fixed by the group. It divides $d$. Applying Bézout to these exponents, also using $c^v\in K_1^{\times v}$, gives the claim. $\square$

**Proof of the conditional corollary.** Continue the countersequence proof of GapField. We work with rational specializations on the filter. By Section 7 and [GapField, equation (3)](GapField.md#1-statement-and-inputs), $V=\epsilon_0 r^{Dap_0}$ with $\epsilon_0=(-1)^{e+1}$, and
$$
             q=A(V)/Q,\qquad x=f(V)/Q=q+\sigma R(V)
$$
come from an absolute finite list of data $r,D,a,e,m,k,\sigma,Q,f$. As usual $x$ denotes a supplier other than $r$. There are at most $2m$ possible values of $x$ at a given $V$, and $a_q$ is one more than the number of such suppliers. Since $q\asymp |V|^t$ and $\deg R<t$, the uniform bound on $q-x$ follows with any positive $\rho$ sufficiently small for the finite list.

Use the path variable $T$ of [Conductor, Section 2](Conductor.md#2-reaching-a-primitive-integral-polynomial), with
$$
   \gcd(u,h)=1,\quad b=hD,\quad \kappa=\epsilon_0 r^{uD},\quad
   V=\kappa T_0^b,\quad T_0=r^{(ap_0-u)/h},\quad X(T)=f(\kappa T^b)/Q .
$$
The parameters $h,u$ can depend on the filter. For a root $\theta$ of the irreducible $X$, let $\alpha=\kappa\theta^b$ and $K_1=\mathbb Q(\alpha)$. The degree of $K_1$ is $t$ and $[\mathbb Q(\theta):K_1]=b$. Apply the lemma with $c=\alpha/\kappa$.

The monic integral polynomial $f$ has coefficient $\pm1$ in degree $t-1$ by [GapField, Section 2](GapField.md#2-a-gap-and-the-sign-test). There is a place above $r$ at which $\alpha$ is a unit, because otherwise all its conjugates would have positive valuation at a fixed extension of the $r$-adic valuation and their sum could not be $\pm1$. Normalize the place to integer value group and let $e_r\le t$ be its value on $r$. Taking valuations of $c^d\in K_1^{\times v}$ gives
$$
          v\mid d\,uD e_r,\qquad v\mid hD,\qquad v\le Dd e_r .
$$
The last inequality uses $\gcd(u,h)=1$, including $u=0,h=1$. The fields $K_1$ come from a finite list, so $v$ is absolutely bounded.

Put $c_0=uD\bmod v$ in $[0,v-1]$ and
$$
        Z(T)=r^{(uD-c_0)/v} T^{b/v},\quad
        \eta=Z(\theta),\qquad \alpha=\epsilon_0 r^{c_0}\eta^v .
$$
We have $Z(T_0)=r^{\lfloor Dap_0/v\rfloor}$ since $v\mid hD$ and $h\mid ap_0-u$. Also $L_1=\mathbb Q(\eta)$, of degree $tv$, and $\eta$ is a root of $f(\epsilon_0 r^{c_0}z^v)$. This gives an absolute finite list of possibilities for $\eta$ and $L_1$.

Every supplier $y$ of $x$ has a rational label $Y(T)$ of degree at most $bt$, with $Y(\theta)$ a root of unity of order $\operatorname{ord}_x y>1$, by [OrderTransfer, Section 4](OrderTransfer.md#4-a-second-generation-of-suppliers) and the exclusion of $r$ in GapField. There are $a_x$ such suppliers. Their roots of unity belong to $L_1$ by definition, and are distinct as in [UnitCofactor, Section 1](UnitCofactor.md#1-statement-and-the-setting-for-a-contradiction), since $q<2x$ eventually. This bounds $a_x$ and all the orders by an absolute constant.

Represent each such root as $H(\eta)$ with $H\in\mathbb Q[z]$ of degree less than $tv$. There are finitely many choices in all. Since $\deg H(Z(T))<bt$, irreducibility of $X$ gives
$$
                       Y(T)=H(Z(T))+wX(T),\qquad w\in\mathbb Q .
$$
Here $w$ is zero or a ratio of leading coefficients of negligible logarithmic height relative to $\log x$, by the path input. Let $B_0$ be a common denominator of the finite collection of $H$. The identity at $T_0$ gives $B_0wx\in\mathbb Z$. Since $x$ is prime and the denominator of $w$ is smaller than $x$ eventually, $B_0w\in\mathbb Z$. Also $H(Z(T_0))=o(x)$, while $0<y\le q$ and $q/x\to1$. Discreteness forces $0\le w\le1$ eventually. This proves the claimed finiteness of the labels as polynomials in $Z$. The labels giving the growing primes $y$ are nonconstant, and $q$ has degree $tv$ in $Z$. Taking $\rho$ also less than the minimum of $1/(tv)$ over the finite nonempty possibilities gives the lower bound for $y$. If there are no possibilities, the nonsplit assertion is vacuous. All finite lists used for the bounds are independent of $\epsilon$, as required. $\square$

These conditions still allow the supply in [GapField, equation (1)](GapField.md#1-statement-and-inputs) to come from other primes. The argument does not iterate automatically. For example a supplier of $y$ can have a label of larger degree than the label of $y$, so the quotient after polynomial division need no longer be constant.
