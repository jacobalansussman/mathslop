# How far apart must the suppliers of one prime be?

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. Consequence at the quarter bound

Use the notation of [the Fermat-prime argument](../Fermat.md). Fix an odd prime $f$ with $f-1$ a power of two. Suppose along hypothetical odd perfect numbers $N$ that $H=\log N\to\infty$ and $W/H\to1/4$, where $W=\log A$ and $A=f^{v_f(N)}$. Eventually the Euler prime $E$ has exponent one and its sole supplier $p$ differs from $f$. Write $P=p^b$, $D=N/(AEP)$, $R=\log D$. For $q\mid D$ prime let $c=a_q=v_q(N)$, $h_q=c\log q$, and $s_q=G_{c+1}(q)$, where $G_d(z)=1+z+\dots+z^{d-1}$. All these $c$ are even.

For **any fixed finite set** $S$ of positive even exponents we obtain

$$
 \liminf\frac1R\sum_{q\mid D,\ a_q\notin S}h_q
 \ \ge\ \prod_{c\in S,\ c+1\ {\rm prime}}\frac1{c+1}. \tag{1}
$$

For example, squares carry at most $2/3+o(1)$ of the log mass of $D$, and squares and fourth powers together at most $14/15+o(1)$. Every fixed ceiling on the exponents misses a positive fraction of the mass. In the four-step first return $f,E,p,q,f$, the same fractions apply to the intermediate choice of $q$, conditionally on this route.

The key is a separate arithmetic statement. If two different bases with the same fixed exponent send almost their entire logarithmic mass to the same growing prime, the ratio of their logarithms must diverge. The proof lifts a root in a polynomial ring and uses a degree bound. It does not require a uniform estimate for a varying prime in a Diophantine approximation theorem.

## 2. Spacing lemma

Fix $c\ge2$, $d=c+1$. Let $p\to\infty$ through primes. Suppose $x<y$ are positive integers and, for $w=x,y$, put $u_w=v_p(G_d(w))$. Assume $u_w>0$ and

$$
                     u_w\log p=(c+o(1))\log w.                    \tag{2}
$$

Then $d$ is prime and $\log y/\log x\to\infty$.

**Reduction to prime length.** Both bases grow because $p\mid G_d(w)$. If $d=ef$ with $e,f>1$, then $G_d(z)=G_e(z)G_f(z^e)$. Once $p>d$, the factors cannot both vanish modulo $p$ since $w^e\equiv1$ makes the second factor congruent to $f$. Each has degree less than $c$, contradicting (2). Here $e,f$ are only integer factors of $d$.

**Lifting a root.** We may now take $d$ prime, and write $G=G_d$. Modulo $p>d$, both bases are nonidentity $d$th roots of unity, so $y\equiv x^j\pmod p$ for $1\le j\le c$. Suppose for a contradiction that along a subsequence $\log y/\log x\to\lambda<\infty$, fixing $j$ on this subsequence. Set $n=\lfloor\lambda\rfloor\ge1$. There exists a rational polynomial $U$ depending only on $d,j,n$ with

$$
      U\equiv z^j\pmod G,\qquad G(U)\equiv0\pmod{G^n},
      \qquad \deg U<cn.                                          \tag{3}
$$

For an explicit choice, take the remainder modulo $G^n$ of

$$
 z^j\sum_{s=0}^{n-1}\binom{-j/d}{s}\big((z-1)G(z)\big)^s .
$$

Indeed $z^d=1+(z-1)G(z)$, so by the truncated binomial identity $U^d\equiv1\pmod{G^n}$. No nontrivial $d$th root of unity has $j$th power one. Thus $U-1$ is coprime to $G$, giving (3).

For sufficiently large $p$ all fixed denominators are units modulo $p$. By (3), $G(U(x))$ vanishes modulo $p^{n u_x}$. Since $G$ has simple roots modulo $p$ and $U(x)\equiv y\pmod p$, we have

$$
                y\equiv U(x)\pmod{p^{\min(u_y,n u_x)}}.            \tag{4}
$$

In detail, the polynomial difference quotient of $G$ at $y,U(x)$ reduces to the nonzero derivative at $y$ modulo $p$. The modulus in (4) is $x^{cn+o(1)}$ by (2). Yet $y=x^{\lambda+o(1)}$ with $\lambda<n+1\le cn$, and $U(x)=O(x^{cn-1})$. Clearing the fixed denominator in (4) thus forces the exact equality $y=U(x)$ eventually.

**Degree obstruction.** The equality implies $\deg U=\lambda=n$, since the growth exponent of a nonconstant polynomial is its degree. Differentiating $G(U)\equiv0\pmod{G^n}$ shows $G^{n-1}\mid G'(U)U'$. Now $G'(U)$ is coprime to $G$ by (3) and simplicity of its roots over the complex numbers. Hence $G^{n-1}\mid U'$. For $n\ge2$ this is impossible since $c(n-1)>n-1=\deg U'$. For $n=1$ the remainder of $z^j$ modulo $G$ is $z^j$ for $j<c$, or $-1-z-\dots-z^{c-1}$ for $j=c$. The only linear possibilities are $z$ and, when $c=2$, $-1-z$. Neither yields $y>x$. This proves the lemma.

**Example with squares.** For $c=2$, $G=z^2+z+1$. At depth $n=2$ the two lifts are

$$
      V=z+(2z+1)G/3,\qquad -1-V,\qquad
      G(V)=G^2(4G+9)/9 .
$$

The positive lift already has degree three. To produce a pair with limiting log ratio in $[2,3)$ the degree would have to be two. At greater depths the derivative argument applies unchanged.

## 3. Concentration within an exponent

At the assumed limit [Sections 5–6 of the parent argument](../Fermat.md) give

$$
 \log E,\log P,R=W+o(H),\qquad p,b\to\infty,\quad \log p=o(H),
$$

where the first relation holds for each of the three quantities. Write $d_q=v_p(s_q)\log p$, $e_q=v_q(\sigma(A))\log q$ and $b_q=\log(s_q/q^{a_q})$. We have

$$
  \sum_{q\mid D}(h_q+b_q-d_q)=o(R),\qquad
  \sum_{q\mid D}(h_q-e_q)=o(R),\qquad \sum_{q\mid D}b_q\le\log2.       \tag{5}
$$

Call a prime good if $h_q+b_q-d_q\le\epsilon h_q$ where $\epsilon\to0$ slowly enough that the total log mass of all other primes is $o(R)$. For instance take the square root of the first sum divided by $R$ plus $1/R$ inside the root. This works by nonnegativity. Good primes supply $p$. In each fixed class $a_q=c$, good primes grow uniformly since $s_q\ge p$. They satisfy (2) uniformly.

For composite $c+1$ the good class is eventually empty by the factorization argument, even with only one base. For prime $c+1$, list all good bases of exponent $c$ in order of decreasing logarithm. The largest ratio of a subsequent logarithm to the preceding one tends to zero, taking this ratio to be zero for lists of length at most one. Otherwise a pair on a subsequence contradicts the spacing lemma. The geometric series bound shows that **one component per fixed exponent suffices up to $o(R)$ log mass**, since the largest term is at most $R$. This applies to all exponents of $S$ simultaneously.

## 4. A gap from the exact abundancy

For each nonempty good class from $S$, retain the largest base. Write the resulting list in decreasing order $q_1>\dots>q_m$, with $c_i=a_{q_i}$. For $0\le j\le m$ put

$$
         D_j=D/\prod_{i=1}^j q_i^{c_i},\qquad R_j=\log D_j.
$$

For $j\ge1$ approximate the exact abundancy $2$ by

$$
          \frac f{f-1}\frac p{p-1}\frac{\sigma(D_j)}{D_j}.
$$

This replaces the abundancies of $A,P$ by their geometric limits and those of $E,q_1^{c_1},\ldots,q_j^{c_j}$ by one. Its numerator is odd before reduction since $D_j$ is an odd square. Consequently the error is at least $1/((f-1)(p-1)D_j)$. The error is at most

$$
          O_S(A^{-1}+P^{-1}+E^{-1}+q_j^{-1})=O_S(q_j^{-1}),
$$

using the finite number of replacements, bounded abundancies and $\log q_j\le R/2$. Thus $\log q_j\le R_j+o(R)$ uniformly in the list. It follows that

$$
       R_{j-1}=R_j+c_j\log q_j\le(c_j+1)R_j+o(R).
$$

Iterating from $R_0=R$ and using the concentration conclusion proves (1). Omitting an empty good class can only increase the lower bound.

Finally the unnormalized weights of the path $p,q,f$ are $d_q e_q/(h_q\log P)$. By (5), $\sum |d_q-h_q|=o(R)$ and $0\le e_q\le h_q$. Therefore $\sum |d_q e_q/h_q-h_q|=o(R)$. This proves the probability statement by normalization.

## 5. Scope and checks

The [checker](check.py) tests the polynomial lifts, simple-root congruences and finite geometric estimates by exact arithmetic. The proof for arbitrary depth and exponent is analytic and algebraic. The result constrains sequences approaching one quarter. The [inverse argument](../Intermediate.md) strengthens (1) by using the incoming copies from $f$ as well. The product in (1) tends to zero as the ceiling grows, so it provides no fixed improvement of the quarter bound itself.
