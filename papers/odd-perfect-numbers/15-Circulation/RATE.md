# A rate for the largest prime factor

Jacob Sussman · AI-assisted proof draft for independent review · 30 December 2026

Write $L_j$ for the $j$-fold iterated natural logarithm of $N$. The following refinement of [Theorem 2](WIDTH.md) only concerns sufficiently large $N$, so these logarithms are positive. With an absolute $c>0$ the proposed estimate is
$$
 \boxed{\displaystyle
  P^3\le N\exp\!\left[-c\left(\frac{L_3}{L_4}\right)^{1/4}\right].}
 \tag{6}
$$
The rate is very slow. It improves the factor multiplying $N$, without removing a fixed power of $N$. The proof of the qualitative result in the main article is independent of this appendix.

## 1. Keeping the residual factors in the equations

We may suppose that the largest prime $q=P$ is Euler of exponent one, since otherwise $q^4\le2N$. Use (4)–(5) of the main article with $p^a$ the sole supplier, $m=\sigma(p^a)/q$, $k=v_p(q+1)$, $X=N/(qp^a)$ and $W=\gcd(X,\sigma(X))$. Put
$$
 R=6N/q^3,\qquad D=\log(2R),\qquad L=\log p .
$$
Then $mW<R$, $p^k<2m$, and
$$
 \sigma(X)=p^{a-k}W,\qquad
 G_{n_x}(x)=w_x p^{e_x}\quad(x\mid X,\ x\text{ prime}),\qquad
 \prod_x w_x=W .
$$
Here $n_x=v_x(X)+1$ is odd and at least three, $e_x=v_p(G_{n_x}(x))$, and $p\nmid W$. We show
$$
                       L\ll D^4\log(2+D).                         \tag{7}
$$
It suffices to treat $p>1000R^2$ since otherwise $L\ll D$. All implied constants are absolute.

## 2. Two small bases must carry the exceptional prime

Take $T=C(RL)^{10}$ with a sufficiently large absolute constant $C$. Rows with $e_x=0$ give an exact subproduct $U$ of $X$ with $\sigma(U)\mid W$, hence $1\le U\le W$. Among the rows with $e_x>0$, at most $\log W/\log 2$ have $w_x>1$.

For the pure rows $w_x=1$ the lengths are primes dividing $p-1$. Indeed every prime factor $\ell$ of $n_x$ forces order $\ell$ for $x$ modulo $p$ by the order argument of Section 2 of the main text. Thus $n_x$ is a power of $\ell$. If it exceeds $\ell$, the factor $G_{n_x/\ell}(x^\ell)$ is greater than one yet congruent to $n_x/\ell\not\equiv0\bmod p$, impossible. For a fixed length use [Yamada, Lemma 3.3](https://www.numdam.org/item/JTNB_2020__32_1_259_0.pdf#page=6) with $r=1$ on the product of the pure components. The reciprocal sum for $x>T$ at that length is $O(\log T/T)$, with constant independent of the length and of $p$. There are at most $L/\log2$ lengths. Therefore
$$
 \sum_{x>T,\ e_x>0} \log I(x^{n_x-1})
 \ll \frac{\log W+L\log T}{T}<\frac1{1000R^2}
$$
after increasing $C$. The inequality follows uniformly since $R\ge1$ and $L\ge1$.

Suppose there is at most one remaining base $x\le T$ with $e_x>0$. Approximate $I(N)$ by $J=I(U)x/(x-1)$ if present, and $J=I(U)$ otherwise. In the former case $x^{n_x}=(x-1)w_xp^{e_x}+1>p$, so replacing the component by its infinite series changes its logarithm by at most $2/p$. Together with the contributions of $p,q$ this gives
$$
 |\log(J/2)|\le 6/p+1/(1000R^2),\qquad |J-2|<1/(10R^2).
$$
But $U$ is an odd square and $I(U)<2$, so $2-I(U)\ge1/U$. If $x>5R$, the extra term $I(U)/(x-1)$ is at most $1/(2R)$. If $x\le5R$, the odd numerator $\sigma(U)x$ is different from the even integer $2U(x-1)$ and the gap is at least $1/(5R^2)$. With no base the gap is at least $1/R$. This contradiction gives two distinct bases as claimed.

## 3. Eliminating the common logarithm

We use the following fixed-dimensional consequence of Matveev's logarithmic-form bound as stated in [Yamada, Lemma 2.1](https://www.numdam.org/item/JTNB_2020__32_1_259_0.pdf#page=4). For $s\le4$ positive integer arguments $u_i\ge2$ and integer coefficients of modulus at most $B\ge2$, a nonzero form $\Lambda=\sum c_i\log u_i$ satisfies
$$
             -\log|\Lambda|\ll\log(2B)\prod_i\log(2u_i).
$$
In the weighted version one can put the largest logarithm last.

Write the two equations as $x^n-1=u p^e$ and $y^j-1=v p^f$ with $u=(x-1)w_x$, $v=(y-1)w_y$. Then $2\le u,v\le TR$, and $V=\log(2TR)\ll D+\log(2L)$. First apply the three-term estimate to
$$
 n\log x-\log u-e\log p=-\log(1-x^{-n}).
$$
This is positive and at most $2x^{-n}$. Since $e\le n\log x/L$, cancellation of $\log x$ gives $n\ll VL\log(2nV)$. Hence $\log(2n),\log(2e)\ll\log(2VL)$, using $\log z\ll\sqrt z$ for $z\ge1$. The same holds for $j,f$.

Multiplying the first form by $f$ and subtracting $e$ times the second cancels $\log p$. The resulting four-term form
$$
      \Lambda=fn\log x-f\log u-ej\log y+e\log v
$$
has modulus at most $2(e+f)/p$. It cannot vanish, since then $(1-x^{-n})^f=(1-y^{-j})^e$ and the reduced denominators would be powers of different primes. Applying the bound again gives
$$
        L\ll V^4\log(2VL)\ll (D+\log(2L))^4\log(2DL).
$$
If $\log(2L)>D$, this bounds $L$ absolutely. Otherwise $L\ll D^4\log(2DL)$, implying (7), first bounding $L$ by a fixed power of $D$ and substituting back.

## 4. Bounding all remaining sizes

Put $Z=2pR$. Each $n_x$ is at most $Z$ by the primitive divisor theorem in [Yamada, Lemma 2.3](https://www.numdam.org/item/JTNB_2020__32_1_259_0.pdf#page=4). In fact $G_{n_x}(x)$ has a prime factor congruent to one modulo $n_x$, and every factor is either $p$ or divides $W$. The hypotheses are $x\ge3$ and odd $n_x\ge3$.

Write $e_x=3s+r$ with $0\le r<3$. Then $G_{n_x}(x)=b(p^s)^3$ where $b=w_xp^r\le Z^2$. The polynomial $G_{n_x}$ has distinct roots, degree $d=n_x-1\ge2$ and coefficients one. Apply [Bérczes, Evertse and Győry, Theorem 2.1, equation (2.4)](https://arxiv.org/pdf/1301.7168#page=4) over the rationals with just the infinite place and exponent three. The field discriminant and the finite-prime product are both one, and the joint coefficient height is $\log b$. In particular
$$
 \log x\le (6d)^{378d^3}\exp(72d^3\log b)
           \le\exp(Z^{O(1)}).
$$
For fixed $n_x,e_x,w_x$ there is at most one positive base by strict increase of $G_{n_x}$. Since $e_x\le n_x\log x/L$ and $w_x\le R$, there are at most $\exp(Z^{O(1)})$ rows. Both $\log X$ and $a=k+\sum e_x$ obey this bound. The same follows for $\log N$ using $q\le G_{a+1}(p)$. Hence
$$
 L_3\ll\log Z\ll D^4\log(2+D).
$$
This implies $D\gg(L_3/L_4)^{1/4}$ by considering separately $D\ge L_3$ and $D<L_3$. Absorbing the constant in $D=\log(12N/q^3)$ proves (6).
