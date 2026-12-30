# A stretched exponential gap below the largest-prime cube bound

**Jacob Sussman** · AI-assisted proof draft for review

Write $q$ for the largest prime divisor of an odd perfect number $N$, and $K=\omega(N)$.

**Theorem.** For an absolute $c>0$ and all sufficiently large odd perfect $N$,
$$
 \boxed{\displaystyle q^3\le N\exp\!\left[-c\max\left\{
 (\log N)^{3/5}(\log\log N)^{1/5},\ K\log(2K)\right\}\right].}    \tag{1}
$$
No restriction on the number of primes, exponents or ranks is assumed. The bound still permits $\log q/\log N$ to tend to $1/3$. It does not prove finiteness or nonexistence.

For the classical $q^3<3N$ of Acquaah and Konyagin see [Zelinsky, p. 1](https://arxiv.org/pdf/1810.11734). We revisit the cut in [the earlier rate estimate](../15-Circulation/RATE.md). The key extra information is the simultaneous congruence at the **full prime power** for every prime outside the cut. A two-polynomial Padé approximation bounds the contribution from one prime. Products of small representatives of roots of unity then control how often a large contribution can recur. The last improvement uses a lower bound for a nonzero linear form in three logarithms.

Sections 1–5 give a self-contained bound with $\sqrt{\log N}$ in place of the first term in (1). Section 6 proves the displayed rate. All logarithms are natural. There is no reliance on recent unverified releases and no priority claim.

## 1. The two-prime cut

Write $G_n(x)=1+x+\cdots+x^{n-1}$ and $I(A)=\sigma(A)/A$. A prime power of odd base has even divisor sum precisely for odd exponent. Thus exactly one prime has odd exponent since $v_2(\sigma(N))=1$. If $q^b$ exactly divides $N$ with $b\ge2$, then $q^b\mid \sigma(N/q^b)$, so $q^{2b}\le2N$. In this case $q^3\le (2N)^{3/4}$. Since $N\ge K!$ gives $K\log(2K)\ll\log N$, both terms in (1) follow for small enough $c$ and large $N$.

Henceforth the exponent of $q$ is one. There is just one prime power $p^a$ in the factorization of $N$ whose divisor sum is divisible by $q$, and all exponents other than that of $q$ are even. Set
$$
  N=qp^a X,\qquad G_{a+1}(p)=qm,\qquad k=v_p(q+1)\le a,\qquad
  p^{a-k}W=\sigma(X).
$$
By exact balance $W$ is a positive integer coprime to $pq$ dividing $X$, and
$$
                  2p^k X=m(q+1)W .
$$
In particular $m$ is coprime to $p$. Put
$$
 A=a+1-k,\qquad t=\frac{(p-1)m-1}{p^k}.
$$
Since $(p-1)m(q+1)=p^{a+1}+(p-1)m-1$ and $k\le a$, $t$ is a positive integer with $p\nmid t$. Reduction modulo $p-1$ gives $t\equiv-1\bmod(p-1)$, hence $t\ge p-2$. Thus $m/p^k>1/2$, and we have
$$
 \boxed{2(p-1)X=W(p^A+t)},\qquad
 \frac{N}{q^3}=\frac{q+1}{2q}\frac{m^2W}{p^k I(p^a)}
                                      >\frac{mW}{6}.              \tag{2}
$$
Here $I(p^a)<3/2$. Define
$$
             R=6N/q^3>mW,\qquad D=\log(2R),\qquad L=\log p.
$$
In particular $t<pR$, $p^k<2R$ and $A\ge1$. All implicit constants below are absolute.

## 2. Counting bases of the same length

For each prime $x\mid X$ put $n_x=v_x(X)+1$, odd and at least three. Factor
$$
              G_{n_x}(x)=w_xp^{e_x},\qquad p\nmid w_x .
$$
Thus $\prod w_x=W$ and $\sum e_x=a-k=A-1$. Call a row pure when $w_x=1$. There are at most $\log W/\log 2$ nonpure rows.

In a row with $e=e_x>0$, abbreviate
$$
 n=n_x,\quad d=n-1,\quad w=w_x,\quad v=\log w,\quad Z=\log x,\quad E=eL,\quad U=A/e.
$$
In particular $d$ is even, $d\ge2$, $U>1$ and
$$
          dZ=E+v-\log I(x^d),\qquad 0<\log I(x^d)<\log(3/2).  \tag{3}
$$

**Length test.** Unless $n$ is prime and $n\mid p-1$, we have both $w\ge x$ and $v\gg\sqrt E$.

Indeed, for composite $n=h\ell$ take its least prime factor $\ell$, so $h\ge\sqrt n$. If $p$ does not divide $G_h(x)$ then $w\ge G_h(x)>x^{h-1}$. Otherwise $p\mid x^h-1$, and the other factor $G_\ell(x^h)$ has $p$-valuation $v_p(\ell)$ by the binomial expansion at $1$ for odd $p$. Hence $w\ge x^{h(\ell-1)}/\ell\ge x^{h-1}$. For prime $n$ the order of $x$ modulo $p$ is $n$ unless $p\mid x-1$. In this exceptional case $p=n$, $e=1$ and $w\ge x^{n-1}/n\ge x^{(n-1)/2}$. These estimates imply the test since $E<nZ$ and $Z\ge\log3$.

**Counting lemma.** Fix a prime length $n\mid p-1$. Among rows with $v\le E/8$, each interval $H\le E<4H/3$, $H>0$, contains at most an absolute constant number of bases. In particular the sum of $E$ over any subset of these rows at this length is at most an absolute constant times its maximum.

Put $b=\lceil H/L\rceil$. All these bases are $n$-th roots of unity modulo $p^b$. There are at most $n$ such classes, since the roots modulo $p$ are simple and each has a unique lift at every step. By (3), $Z<3H/(2d)$, so each base is below $p^b$. This suffices for $d<8$. For $d\ge8$, two different bases $x,y$ would give distinct products $x^i y^j$ for $i,j\ge0$, $i+j\le d/2$, all below $p^b$ and all such roots. There are $(d/2+1)(d/2+2)/2>d+1$ products, impossible. The last assertion follows by summing over geometric intervals.

Since the product of the distinct eligible lengths divides $p-1$, their number is $O(L/\log(2+L))$ by comparison with a factorial. Take a representative family $\mathcal I$ consisting of all nonpure rows with $e>0$ and just one with maximal $e$ per pure length. Then
$$
   \sum_{i\in\mathcal I} E_i\gg (A-1)L,\qquad
   \sum_{i\in\mathcal I}\log(2w_i)\ll D+L/\log(2+L).             \tag{4}
$$

## 3. A bound from the full power of the base

**Lemma.** Uniformly in every row with $e>0$,
$$
                       E\ll L+D+U\log(2w).                      \tag{5}
$$

We have $x^d\mid W(p^A+t)$ and $w(1-x)p^e=1-x^{d+1}$. Take $h\in\{1,2\}$ and a positive integer $j$ such that $s=je-hA$ satisfies $|s|\le e/3$. Indeed either $U$ lies within $1/3$ of an integer or $2U$ does. In particular $j\ll U$. Thus
$$
 x^d\mid W[C+J(1-x)^j],\qquad
 C=p^{\max(-s,0)},\quad J=-(-t)^h w^j p^{\max(s,0)}.             \tag{6}
$$
To check this, reduce $W p^{hA}$ to $W(-t)^h$ and multiply by $[w(1-x)]^j p^{\max(s,0)}$. We retain the factor $W$ throughout, including when $x\mid W$. The bracket in (6) is odd and
$$
       \log(W\max(C,|J|))\le E/3+O(L+D+U\log(2w)).
$$

Write $M=d/2$. If $j\le M$, bounding (6) directly gives
$$
              d Z\le M Z+E/3+O(L+D+U\log(2w)).                  \tag{7}
$$
For $j>M$ we reduce to the same degree $M$ as follows. For either $(a,b)=(M-1,M)$ or $(M,M-1)$ define
$$
\begin{aligned}
 P_{a,b}(T)&=\sum_{i=0}^a \binom{a+b-i}{b}\binom{j-b+i-1}{i}T^i,\\
 Q_{a,b}(T)&=\sum_{i=0}^b (-1)^i\binom{a+b-i}{a}\binom{j+a}{i}T^i.
\end{aligned}
$$
Then $P_{a,b}(T)(1-T)^j\equiv Q_{a,b}(T)\pmod{T^d}$. Indeed extract the coefficient of $Y^a$ from
$$
                  (1-T+Y)^{j+a}(1+Y)^{b-j}.
$$
Substituting $Y=(1-T)V$ and dividing the coefficient of $V^a$ by $(1-T)^a$ gives the left side on expanding $(1+V-TV)^{b-j}$. Expanding first in $T$ gives the right side through degree $d-1=a+b$, since the coefficient for $b<i\le a+b$ involves $\binom{a+b-i}{a}=0$.

The determinant of the two rows $(P,Q)$ is divisible by $T^d$. Its degree is exactly $d$, since the two products have degrees $2M-2$ and $2M$ with nonzero leading coefficients. Thus it is nonzero at $x$. At least one of the two integers $W(CP(x)+JQ(x))$ is nonzero and both are divisible by $x^d$. Each polynomial has degree at most $M$ and sum of absolute coefficients $\exp(O(j))$, by the binomial formulas and $M<j$. Bounding the nonzero integer proves (7) again.

By (3), $dZ\ge E-\log(3/2)$, so (7) proves (5). $\square$

## 4. Bounding the prime that supplies $q$

We claim $L\ll D$. Suppose instead $L/D\to\infty$ on a sequence. Then $k=0$ since $kL\le D$, so $A=a+1\ge3$. Put
$$
                S=AL,\qquad B=D+L/\log(2+L)=o(L).
$$
In (4) keep only representatives with $E\ge c_0 S\log(2w)/B$ for a sufficiently small absolute $c_0>0$. The loss is at most $O(c_0 S)$, so the remaining sum is $\gg S$. Uniformly on the remaining rows,
$$
           U\log(2w)\ll B,\qquad e=O(1),\qquad A\log(2w)\ll B .
$$
Here the middle assertion follows from (5) and the last follows by multiplying the first by $e$. In particular $A=o(L)$.

By (2) we now have $2X=W(G_A(p)+m)$. Eliminate $p$ by the integer polynomial
$$
 F(T)=\operatorname{Res}_Y\!\left(w(1-T)Y^e-1,\ G_A(Y)+m\right).
$$
The resultant is an integral polynomial combination of the inputs by the adjugate of the Sylvester matrix. Evaluating at $Y=p$ gives
$$
                       x\mid W F(0),\qquad x^d\mid W F(x).
$$
Indeed the first input at $T=0$ is $G_n(x)-1$, and at $T=x$ is $-x^{d+1}$.

At either value of $T$, all roots of the first input have modulus at most one. No such $y$ solves $G_A(y)+m=0$, since then $y^A+my=m+1$ would force $y=1$ by equality in the triangle inequality, while $G_A(1)+m>0$. Thus both resultants are nonzero. Their absolute values are bounded by $|w(1-T)|^{A-1}(A+m)^e$ using the product over those roots. Consequently
$$
 Z\le D+(A-1)v+e\log(A+m)=o(L),\qquad
 dZ\le (A-1)Z+o(L).
$$
The error estimate uses $\log m\le D$, $A\ll B$ and $e=O(1)$. By (3), $dZ\ge L-O(1)$, so $d\to\infty$, $d\le 2A$ eventually, and $Z\gg L/A$. Therefore $A\to\infty$ and $v=O(B/A)=o(Z)$.

The length test forces $n$ prime dividing $p-1$, and $v\le E/8$ eventually. There are $O(A/\log A)=o(A)$ such lengths up to $2A+1$. Here and below we use the elementary estimate $\pi(y)\ll y/\log y$ for $y\ge3$, obtained by bounding the product of primes in $(r,2r]$ by $\binom{2r}{r}\le 4^r$ for integer $r$, summing on dyadic intervals and separating primes below $\sqrt y$. Each length contributes $O(L)$ by the counting lemma and bounded $e$. The retained sum is $o(AL)$, a contradiction. This proves $L\ll D$.

## 5. The number of factors and an elementary estimate

We retain $S=AL$. When $A\ge2$ apply (4) again with $L\ll D$ and keep the representatives with
$$
                E\ge c_1 (S/D)\log(2w)                           \tag{8}
$$
for a sufficiently small absolute $c_1>0$. Their sum is $\gg S$, and (5) gives $E\ll D$ on every retained row since $U=S/E$. There are $O(D)$ representatives, hence $S\ll D^2$. This also holds for $A=1$. From $q\le G_{a+1}(p)$, $a=A+k-1$, $kL\le D$ and $N=q^3R/6$ we get
$$
                         \log N\ll S+D\ll D^2.                   \tag{9}
$$

We next show $K\ll D/\log(2+D)$. It suffices to consider large $D$. The rows with $e=0$ have product of their distinct bases at most $W$, giving $O(D/\log D)$ of them by the factorial bound. The rows with $w>Y=D^{1/16}$ number $O(D/\log D)$ since $\prod w=W$.

Among rows with $e>0$ and $w\le Y$, discard $x\le Y^5$ at a cost of at most $Y^5$ rows. The others have $w<x$ and $E\ge dZ-v>9\log Y$. They have prime length $n\mid p-1$, with $v\le E/8$. For any such length the count is $O(\log(2A))=O(\log D)$ by the counting lemma over $1\le e\le A$. If $w>1$, a prime $s\mid w$ satisfies either $n=s$ or $n\mid s-1$ by the same order argument, giving $n\le Y$. Thus all these nonpure rows cost $O(Y\log D)$.

Pure lengths at most $\sqrt D$ cost $O(\sqrt D\log D)$. At a larger pure length, if $x<y$ are bases with exponents $e<f$ in their outputs $p^e,p^f$, then $1,x,\ldots,x^{n-1}$ already represent all $n$-th roots of unity modulo $p^e$. All are below $p^e=G_n(x)$ and distinct. Hence $y\ge p^e$, since a different prime cannot equal a power of $x$. Thus $f>(n-1)e$. With $A\ll D^2$, only $O(1)$ such rows occur at each large length. The number of lengths is $O(L/\log(2+L))=O(D/\log D)$, proving the claimed bound for $K$ including $p,q$.

## 6. A pair with equal exponent

Put $F=S/D$ in this section. We claim
$$
                 F^3\ll D^2/\log(2+D).                          \tag{10}
$$
By (9) we may take $D$ large, and we may assume $F>D^{3/5}$, as otherwise (10) is immediate. In particular $A\ge2$ since $L\ll D$. Use precisely the representatives retained in (8). They have $E\ll D$ and
$$
                   v\ll E/F=o(\sqrt E),\qquad E\gg F.
$$
Thus $n$ is prime dividing $p-1$ by the length test, and the counting lemma bounds the total $E$ per length by $O(D)$.

Discard lengths $n\le c_2 F\log D$ for a sufficiently small fixed $c_2>0$. Since $\log F>(3/5)\log D$, the prime counting bound charges only $O(c_2 FD)$ for large $D$. The remaining sum is still $\gg S$. Hence at least $\gg F$ distinct prime lengths remain. Their product divides $p-1$, giving $L\gg F\log D$. Consequently
$$
                       e\ll D/(F\log D)=o(F).
$$
Two distinct remaining rows must have the same positive integer $e$.

Write $x_i,n_i,w_i$ for this pair and $u_i=(x_i-1)w_i$, $i=1,2$. Now $x_i^{n_i}-1=u_i p^e$. Consider
$$
      \Lambda=n_1\log x_1-n_2\log x_2-\log(u_1/u_2).
$$
It equals $\log(1-x_2^{-n_2})-\log(1-x_1^{-n_1})$, nonzero by unique factorization, with $|\Lambda|\ll\exp(-E)$. The arguments are positive rationals, the last coefficient is $-1$, and $n_i\ll D$ by (3). For a positive reduced fraction $a/b$ put $h^*(a/b)=\max(1,\log a,\log b)$. By the length cutoff and (8),
$$
   h^*(x_i)=Z_i\ll E/(F\log D),\qquad
   h^*(u_1/u_2)\le\max(1,\log u_1,\log u_2)\ll E/F .
$$
Apply [Bugeaud, Theorem 1.1, inequality (1.2)](https://arxiv.org/pdf/2209.00275#page=2) with three logarithms, field degree one and maximum coefficient $\ll D$ (taking at least 3). It gives
$$
 E-O(1)\le-\log|\Lambda|
       \ll \left(\frac{E}{F\log D}\right)^2\frac{E}{F}\log D .
$$
This proves (10) since $E\ll D$. Thus $(\log N)^3\ll D^5/\log D$ by (9) and $D\to\infty$. Also $\log\log N\ll\log D$ and $K\log(2K)\ll D$. Using $D=\log(12N/q^3)$ and absorbing the additive constant proves (1). $\square$

## Reproducibility

Run [verify.py](source/CubeGap-source/verify.py) with Python 3. It tests the congruences, Padé identities, determinant degrees, and arithmetic examples behind the counting and resultant arguments. These finite checks are regression tests. The proof of the uniform estimates is the argument above.
