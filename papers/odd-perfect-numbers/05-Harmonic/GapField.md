# Which primes can supply the other suppliers of the largest prime?

**Jacob Sussman** · AI-assisted proof draft for review

In the remaining nonsplit case of [BoundedBase](BoundedBase.md), a prime $r$ of growing exponent supplies the largest prime $q$. Each other supplier $x$ is very close to $q$. We prove that **all supply to each such $x$ comes from outside this group and from primes other than $r$**. The group also cannot send supply to the other growing factors of the divisor sum from $r$. The second conclusion concerns where supply can go, independently of how many such factors there are.

The arithmetic application is conditional. We give the polynomial arguments separately. None of the results excludes the existence of the group itself.

## 1. Statement and inputs

Let $N$ be odd, $4\nmid\sigma(N)$, $D_N=N/\gcd(N,\sigma(N))$, $a_p=v_p(N)$ and $n_p=a_p+1$. A prime $p\mid N$ supplies a prime $s$ if $s\mid S_{a_p}(p)$, where $S_i(z)=1+\cdots+z^i$. Assume the inputs and preceding arguments of [BoundedBase, Section 1](BoundedBase.md#1-conditional-theorem), in particular the rational logarithmic frame inequality [(F)](Jets.md#2-the-exact-height-input) and the path arguments of [OrderTransfer](OrderTransfer.md#2-how-the-polynomial-identities-arise). The [external frame input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Vojta/WeakDiscriminant/Statement.lean#L23-L79) has not been independently proved here.

**Theorem 1 (conditional).** Fix $\epsilon>0$. Take the constants $K,N_0,\delta>0$ in BoundedBase, increasing $K,N_0$ and decreasing $\delta$ as needed. Suppose $N>N_0$, $D_N<N^\delta$, the largest prime $q\mid N$ satisfies $q\ge N^\epsilon$ and $a_q>1$, and $r$ supplies $q$ with $n_r>K$. The possible split alternative there is unchanged. In the other alternative write
$$
    n_r=gaP,\quad e=\operatorname{ord}_q(r^{aP})\mid g,\quad
    q=\Phi_{eP}(r^a),\quad Q=\Phi_e(r^a),\qquad g,a,r\le K
$$
for the common choice of $g$ there and a prime $P$ outside $ga$. Put
$$
    I=\{x\ne r:x\text{ supplies }q\},\qquad C=\{q\}\cup I,\qquad
    M_C=\prod_{y\in C}y^{a_y}.
$$
Then $|I|=a_q-1$ and the following hold.

1. No member of $C\cup\{r\}$ supplies any $x\in I$. In particular
$$
      \gcd(M_C,\sigma(M_C))=q^{a_q-1},\qquad
      D_{M_C}=q\prod_{x\in I}x^{a_x}.                                  \tag{1}
$$
2. Every prime divisor of $a$ divides $e$. We have $q=\Phi_{eaP}(r)$ and
$$
         \gcd\left(\sigma(M_C),
           \prod_{\substack{d\mid ga\\d\ne ea}}\Phi_{dP}(r)\right)=1.     \tag{2}
$$

The product in (2) includes even those prime factors that are small compared with every fixed power of $N$. We do not claim coprimality with the fixed part $r^{ga}-1$.

**Reduction.** Use the countersequence proof in BoundedBase with $K,N_0\to\infty$ and $\delta\to0$. Work on its filter with fixed $r,g,a,e,Q$ and $P\to\infty$. In particular $P\nmid ga$ eventually. Let $m$ be the product of the distinct odd primes of $e$, $j$ their count, $D=(\text{odd part of }e)/m$, and put
$$
 \begin{gathered}
    A=\Phi_m,\quad t=\varphi(m),\quad \epsilon_0=(-1)^{e+1},\quad
    S=r^{aD},\quad V=\epsilon_0 S^P,\\
    j\ge21,\quad Q=A(\epsilon_0 S)\ge 3^t/2,\quad
    \gcd(Q,m)=1,\quad q=A(V)/Q.
 \end{gathered}
$$
These follow from [CofactorSize](CofactorSize.md) and BoundedBase. Here $Q$ is odd and $4\nmid n_r$. We use the following facts from [UnitValues, Section 5](UnitValues.md#5-conditional-application-to-the-largest-prime), [Conductor, Sections 2–4](Conductor.md#2-reaching-a-primitive-integral-polynomial) and the second-generation inputs recalled in [UnitCofactor](UnitCofactor.md#1-statement-and-the-setting-for-a-contradiction), before imposing $Q=1$.

* The column at $q$ is filled and each of its suppliers contributes once, including $r$. There are finitely many others, with their positive count and exponents fixed on the filter. Each $x\in I$ has, with data depending on $x$, the form
$$
  x=q+\sigma R(V)=f(V)/Q,\quad x/q\to1,\quad
  f=A+\lambda R,\quad \lambda=\sigma Q,\quad \sigma\in\{1,-1\},\quad
  R=z^k\bmod A,\quad t<k<m.                                               \tag{3}
$$
Here $\sigma$ without an argument denotes a sign. We have $f(\epsilon_0 y)>0$ for $y>1$ and $\sigma R(\epsilon_0 y)<0$ for sufficiently large $y$.
* The path variable $T$ represents $V$ by $\kappa T^b$ for fixed $\kappa\in\mathbb Q^\times$ and positive integer $b$. The polynomial $f(\kappa T^b)$ is irreducible over $\mathbb Q$, so $f$ is irreducible too. For a root $\theta$ set $\alpha=\kappa\theta^b$, $K_x=\mathbb Q(\alpha)$. By Conductor either $K_x$ contains a root of unity of odd prime order or, for some $\eta=\pm1$,
$$
              f(\eta z^2)\equiv f(z)f(-z)\pmod 4.                       \tag{4}
$$
The reversal there is equivalent since $t$ is even.
* The prime $r$ cannot supply $x$. For each supplier $y$ of $x$, its label at $\theta$ is a root of unity of order $\operatorname{ord}_x y>1$. In particular this applies to the labels in (3) and $A(V)/Q$ if they supply $x$. For these particular labels it also follows directly by a rational polynomial Bézout identity since $x\to\infty$ and the data and exponents are fixed.

The last two assertions of Theorem 1 will hold eventually for these fixed data, contradicting any countersequence to the sharpened alternatives.

## 2. A gap and the sign test

Let $L=\deg R$, $J=t-L$ and $H=\|R\|_1$, the sum of absolute coefficients. We first show $J\ge3$. At $y=2H$ the leading term of $R(\epsilon_0 y)$ controls the sign and its magnitude after summing is at least $y^L/2$. By the two signs in Section 1 and the bounds in [CofactorSize, Sections 3–4](CofactorSize.md#3-the-elementary-real-bound),
$$
       3^t/2\le Q<8(2H)^J,\qquad
       J>\frac{t\log 3-\log 16}{\log 2+12\sqrt m}>2.
$$
Indeed $m/t\le j+1$ and $t\ge2^j$ with $j\ge21$, so the numerator exceeds $t$ and $26\sqrt m<t$.

**Lemma 2.** For odd squarefree $m>1$, any odd $\lambda$ and any $R=z^k\bmod A$ with $J\ge3$, both signs in (4) fail.

**Proof.** Reverse $f$ in degree $t$. The reversal agrees with $A$ in degrees zero through two by reciprocity. Since $A(z)A(-z)=A(z^2)$ and the linear coefficient of $A$ is $-\mu(m)=\pm1$, the degree-two coefficient of (4) after reversal forces $\eta=1$.

At each primitive $m$-th root $\xi$, $f(\xi)=\lambda\xi^k$ and $f(\xi^2)=\lambda\xi^{2k}$. Taylor expansion at $\xi$ gives
$$
       \lambda\xi^{2k}\equiv f(\xi)^2-2\xi f'(\xi)f(\xi)\pmod4.
$$
Divide by the unit $f(\xi)$ modulo 4, cancel a factor of 2 and reduce at a prime above 2. This gives $\xi f'(\xi)=c f(\xi)$ where $c=(\lambda-1)/2\bmod2$. The primitive roots stay distinct since $m$ is odd. Hence $A\mid z f'-cf$ over $\mathbb F_2$.

If $c=0$, $zf'$ has degree less than $t$ but its term of degree $t-1$ is nonzero. If $c=1$, monicity gives $zf'+f=A$, impossible since the left side has only even powers and $A$ has a linear term. $\square$

## 3. Which orders can occur?

**Lemma 3.** Suppose $m$ is odd squarefree with at least two prime factors, $\gcd(m,\lambda)=1$ and $J\ge2$. For every prime $p\mid m$, $f\bmod p$ is not a proper power even over $\overline{\mathbb F}_p$.

**Proof.** Write $B=\Phi_{m/p}\bmod p$ and $s=\deg B=t/(p-1)$. We have $A=B^{p-1}$ in characteristic $p$. Suppose $f=h^n$ with $n>1$. The two leading degrees $t,t-1$ have nonzero coefficients, so $p\nmid n$. We have
$$
          h^n\equiv\lambda z^k\pmod{B^{p-1}},\qquad
          B^{p-2}\mid nz h'-kh.
$$
The divisibility follows by applying $z\,d/dz-k$ and cancelling $h^{n-1}$, which is coprime to $B$. Now $\deg h=(p-1)s/n<(p-2)s$ except possibly when $p=3,n=2$. If the derivative expression vanishes identically, the exponents of $h$, and hence those of $f$, each occupy a single residue class modulo $p$. This contradicts the leading terms.

In the exception a nonzero expression must be proportional to $B$ but is missing the class $i$ with $ni\equiv k\bmod3$. The nonzero coefficients of $B$ in degrees $0,1,s-1,s$ cover all classes unless $s\equiv1\bmod3$. In that case all primes dividing $m/3$ are $2\bmod3$. If $\mu(m/3)=-1$, the quadratic coefficient of $B$ is one by the cyclotomic product. If $\mu(m/3)=1$, let $a_0$ be the least prime divisor of $m/3$. Through degree $a_0$ the product agrees with $(1-z)/(1-z^{a_0})$, giving coefficient one at $a_0\equiv2\bmod3$. This supplies the missing class in either case. $\square$

**Consequences for (3).** Write $\mu(K_x)$ for the group of roots of unity and $d_x=|\mu(K_x)|$. Then
$$
     \gcd(d_x,m)=1,\qquad d_x\mid x-1,\qquad
     d_x\mid\ell-1\quad\text{for every prime }\ell\mid Q.                \tag{5}
$$
Indeed if $K_x$ contains a primitive $p$-th root for an odd prime $p$, then $p-1\mid t$ and $f\bmod p$ is a $(p-1)$-st power. The monic factors obtained by conjugating the minimal polynomial of $\alpha$ over $\mathbb Q(\zeta_p)$ have integral coefficients and identical reductions at the totally ramified prime. Thus Lemma 3 excludes $p\mid m$.

At every $\ell\mid Q$, the element $\epsilon_0 S$ has order $m$ modulo $\ell$ since $\ell\nmid m$ and $A(\epsilon_0 S)=Q$. Thus $f\bmod\ell=A\bmod\ell$ splits simply. There is also a simple root modulo $x$ from $f(V)=Qx$, since $x$ eventually avoids the nonzero fixed discriminant. By Hensel lifting, $K_x$ embeds in $\mathbb Q_\ell$ and in $\mathbb Q_x$. Reduction preserves the order of roots of unity over these odd rational primes, since principal units are torsion-free by the binomial theorem. This proves (5).

By Lemma 2 and the two alternatives in Section 1, some odd prime $p\mid d_x$ must occur. Hence $Q\equiv1\bmod p$ and
$$
       p\nmid m,\qquad p-1\mid t,\qquad
       A+\sigma R\text{ is a }(p-1)\text{-st power modulo }p.           \tag{6}
$$
Also $K_x$ has no real embedding, so $f$ is positive on the whole real line. At $0,1,-1$ we have $A=1$, giving $\sigma R(0),\sigma R(1),\sigma R(-1)\ge0$. The field in (5) is the field of $\alpha$, which may be smaller than the field of $\theta$.

## 4. Integer traces exclude all internal supply to $I$

**Lemma 4.** Let $A,f$ be monic integral polynomials of the same degree $t$, congruent modulo $Q$. Suppose $f$ is irreducible with root $\alpha$, and $G\in\mathbb Z[z]$ has $|G(\xi)|\le B$ at every root $\xi$ of $A$, where $B\ge1$ and $t(1+B^t)<Q$. If $G(\alpha)$ is a root of unity of order $d$, then $G(\xi)$ has order $d$ for every such $\xi$.

**Proof.** For $1\le i\le t$, the sums of $G(z)^i$ over the roots, with multiplicities, are integers congruent modulo $Q$ for the two polynomials. They are the traces of $G$ applied to the corresponding companion matrix and raised to power $i$. All conjugates of $G(\alpha)$ have order $d$, so the two sums have absolute values at most $t$ and $t B^i$. Their difference is therefore zero. Newton's identities over $\mathbb Q$ now give identical multisets of images. $\square$

Suppose $y\in C$ supplies $x\in I$. At the root of the label of $x$, the label of $y$ becomes $G(\alpha)$ with
$$
        G=-\sigma_x R_x\quad (y=q),\qquad
        G=\sigma_y R_y-\sigma_x R_x\quad(y\in I).
$$
These are integral polynomials of degree below $t$. By (3), at every primitive $m$-th root $\xi$ we have $|G(\xi)|\le2$. Also $t(1+2^t)<3^t/2\le Q$ for $t\ge2^{21}$. Apply Lemma 4. The order of $G(\alpha)$ must occur in $\mathbb Q(\xi)$, so divides $2m$ by the cyclotomic degree formula. By (5) the order is one or two. Hence $G$ is identically $1$ or $-1$, since its value is the same sign at all $t$ primitive roots and $\deg G<t$. But $G(V)=y-x$ is even. This excludes the edge.

Together with the earlier exclusion of $r$ supplying $x$, this proves the first assertion. The only internal edges now are precisely those from $I$ to $q$, with multiplicity one each, giving (1). In particular the exact factor $D_{M_C}$ has to divide $\sigma(N/M_C)$ whenever $N$ is perfect, by multiplicativity and cancellation.

## 5. The other factors supplied by $r$

If a prime $l\mid a$ did not divide $e$, then eventually $l\nmid eP$ and
$$
       \Phi_{eP}(r^a)=\Phi_{eP}(r^{a/l})\,\Phi_{leP}(r^{a/l}).
$$
Both factors exceed one by the product over complex roots for arguments at least 3. This contradicts primality. So every prime factor of $a$ divides $e$, giving $q=\Phi_{eaP}(r)$ and $Q=\Phi_{ea}(r)$ by the substitution identity at primes dividing the index. Since $4\nmid ga$ and $e\mid g$, the polynomial
$$
        B(z)=\Phi_{ea}(z)=A(\epsilon_0 z^{aD})
$$
divides $z^{ga}-1$. Use $Z=r^P$, so the primes of $C$ have polynomial labels
$$
        Y_q(z)=B(z)/Q,\qquad
        Y_x(z)=B(z)/Q+\sigma_x R_x(\epsilon_0 z^{aD}),\qquad y=Y_y(Z).
$$

Let $\xi$ be any root of $(z^{ga}-1)/B(z)$. Then $B(\xi)/Q$ is nonzero with all conjugates of absolute value less than one. Indeed
$$
       \|B\|_1=\|A\|_1\le(m+1)\exp(3\sqrt m)<3^t/2\le Q
$$
by the Cauchy estimate in [CofactorSize, Section 4](CofactorSize.md#4-a-harmonic-estimate) and $26\sqrt m<t$. Its norm therefore precludes integrality. Adding an algebraic integer preserves nonintegrality, so no $Y_y(\xi)$ is a root of unity.

Thus $S_{a_y}(Y_y(z))$ is coprime over $\mathbb Q$ to $(z^{ga}-1)/B(z)$. Clear a fixed polynomial Bézout identity and evaluate at $Z$. The gcd of the integer values divides a fixed nonzero integer. For every $d\mid ga$ with $d\ne ea$, $\Phi_{dP}(r)$ divides the second value, by $\Phi_d(r^P)=\Phi_d(r)\Phi_{dP}(r)$. Every prime dividing $\Phi_{dP}(r)$ tends to infinity uniformly as $P\to\infty$. Indeed it is either $P$ or the order of $r$ modulo that prime is divisible by $P$, by the cyclotomic identity in that characteristic. This proves (2) simultaneously for the fixed finite list of $y$ and $d$. The contradiction to a countersequence proves Theorem 1. $\square$

## 6. What the count leaves open

Equation (1) measures the required incoming supply. In the fixed family,
$$
         \log D_{M_C}=\left(1+\sum_{x\in I}a_x\right)\log q+o(1)
$$
since $x/q\to1$. The outside primes may still supply all of it. Equation (2) does not exclude longer paths passing through those outside primes. Even eliminating this family would leave the split case, the case of bounded exponents for all suppliers, largest primes of exponent one, and sequences with $\log q=o(\log N)$. These arguments do not rule out isolated solutions.

## 7. Reproducible checks

The [checker](source/GapField-source/verify.mjs) constructs $\Phi_m$ by exact divisions and all remainders in the range $t\le k<m$ by successive shifts and reductions. It checks the return to 1 at $k=m$. It runs through the 19 odd squarefree composite $m\le115$, covering 419 positions. At the indicated gaps it tests both signs in (4) for both odd classes of $\lambda$ modulo 4 and tests all nonzero $\lambda$ modulo each prime $p\mid m$ for Lemma 3. For the latter it suffices to test prime exponents $n\mid t$ different from $p$. The unique possible monic root is recovered coefficient by coefficient since $n$ is invertible. This also tests powers over the algebraic closure by uniqueness.

For $t\le24$ it additionally uses $Q=A(3)$ to compare traces of powers for signed remainders and differences, by exact Newton sums and polynomial reduction with arbitrary-precision integers. These are checks of congruences and bounds on the $A$ side, without assuming any actual prime labels. Small cases need not satisfy the size hypothesis of Lemma 4. The other tests use integers below the exact arithmetic limit of JavaScript, with degree below 115, separate coefficient bounds of 1000, and modular multiplication reduced after each addition.

Run `node verify.mjs`. The Node run rejected all 948 sign tests and 12,392 power tests and passed 14,096 trace comparisons. This does not check the external input or the full conditional argument.
