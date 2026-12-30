# No single intermediate component can carry a fixed share

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. The equality case

Use the [quarter bound](Fermat.md), with $f$ any fixed odd prime such that $f-1$ is a power of two. Assume along hypothetical odd perfect numbers
$$
          H=\log N\longrightarrow\infty,\qquad
          W/H=v_f(N)\log f/H\longrightarrow1/4 .
$$
Write $A=f^a$, $E$ for the Euler prime, $p$ for its sole supplier, $P=p^b$, and $D=N/(AEP)$. Sections 5–6 of that argument give this decomposition eventually and show
$$
 \log E,\ \log P,\ \log D=W+o(H),\qquad p,b\to\infty .
$$

**Proposed theorem.** For prime divisors $q$ of $D$, write $c_q=v_q(D)$ and $h_q=c_q\log q$. Then
$$
  \max_{q\mid D}h_q=o(H),\qquad
  \sum_{q\mid D,\ c_q\le K}h_q=o(H)\quad\text{for every fixed }K.     \tag{1}
$$
In particular
$$
  \log\operatorname{rad}(N/E)=o(H),\qquad
  \log\operatorname{rad}(f^{a+1}-1)=o(H).                           \tag{2}
$$
The walk returns by $f,E,p,q,f$ with probability tending to one. Every individual choice of $q$ has probability tending uniformly to zero, and the chance of choosing $c_q\le K$ tends to zero for every fixed $K$.

The first claim of (1) uses the arithmetic on both sides of the intermediate component. The second combines it with the [spacing lemma](spacing/README.md), strengthening the finite-exponent estimates there.

## 2. An exact identity with small coefficients

Write $s_f=G_{a+1}(f)$ with $G_d(x)=1+x+\dots+x^{d-1}$. Use $k=v_f(E+1)$, $C=(E+1)/f^k$, $B=f^{a+1-k}$, $m=G_{b+1}(p)/E$ and put
$$
             U=(p-1)mC,\qquad Z=U+B(1-(p-1)m).
$$
The logarithms of $C,B,m,p$ are $o(H)$ since $k\log f=W+o(H)$, $\log P,\log E=W+o(H)$ and $b\to\infty$. Thus $\log U,\log|Z|=o(H)$, with $Z$ odd. The equality $p^{b+1}-1=(p-1)mE$ gives
$$
                   Bp^{b+1}=U(f^{a+1}-1)+Z .                         \tag{3}
$$

Suppose some intermediate component has $h=h_q=c\log q$ with $c=c_q$ and $h/H$ tending to a positive limit on a subsequence. Write $e=v_q(s_f)$, $G=G_{c+1}$, $j=v_p(G(q))$. From the two nonnegative loss sums in (8) of the quarter bound,
$$
       (c-e)\log q=o(H),\qquad j\log p=h+o(H).
$$
In particular $j>0$ eventually. Pass to a further subsequence on which either $c$ is fixed or $c\to\infty$. Define
$$
    M=s_f/q^e,\quad B_0=Bq^{c-e},\quad U_0=(f-1)U,\quad Z_0=Zq^{c-e}.
$$
Then $B_0,U_0,|Z_0|$ have logarithms $o(H)$. Multiplying (3) by $q^{c-e}$ gives
$$
                  B_0p^{b+1}=U_0 q^c M + Z_0.                       \tag{4}
$$

## 3. Inverting the intermediate component

Let $\lambda=\lim W/h\ge1$ and $n=\lfloor\lambda\rfloor$. This positive integer is fixed even when $c$ grows. Define
$$
 R(z)=\sum_{i=0}^{\min(n,c-1)}(-1)^i\binom{n}{i}z^i,\qquad
 S(z)=\frac{1-G(z)^n R(z)}{z^c}.
$$
These are integral polynomials since $G(z)(1-z)=1-z^{c+1}$ and $R(z)\equiv(1-z)^n\bmod z^c$. In particular $z^c S(z)=1-G(z)^n R(z)$. Reducing (4) gives
$$
       U_0 M\equiv -Z_0 S(q)\pmod {p^{\min(nj,b+1)}}                 \tag{5}
$$
because $q\ne p$. The log modulus is $nh+o(H)$, including at integral $\lambda$. But $\log M=(\lambda-1)h+o(H)$ and $\lambda-1<n$.

* For fixed $c$, $\deg S\le cn-1$, saving at least $\log q=h/c$ in the exponent compared to $nh$.
* For $c\to\infty$, eventually $R(z)=(1-z)^n$. Hence $S(q)=[1-(1-q^{c+1})^n]/q^c$ and $|S(q)|\le 2\exp((n-1)h+n\log q)$, with $\log q=o(H)$.

Both sides of (5) are exponentially smaller than the modulus in absolute value, so they agree over the integers. Substitution in (4) and cancellation of $q^{c-e}$ force
$$
                       Bp^{b+1}= Z G(q)^n R(q).                      \tag{6}
$$

## 4. Two ways the identity fails

If $c>n$ then $R(q)=(1-q)^n$ is even and the left side of (6) is odd. This also eliminates the entire growing-exponent case.

Otherwise $c$ is fixed. The prime $p$ tends to infinity and $G(q)$ has $p$-part of log size $h+o(H)$. Thus $c+1$ is prime. Indeed if $c+1=uv$ with $u,v>1$, the factors $G_u(q)$ and $G_v(q^u)$ have degrees less than $c$ in $q$ and cannot both be divisible by $p>c+1$. Neither alone could supply $j$ copies.

Now $G$ is irreducible over the rationals by Eisenstein after shifting the variable by one. The polynomial $R$ is nonconstant, with linear coefficient $-n$, and has degree less than $c$. Thus $G$ and $R$ are coprime. A fixed nonzero integer is an integral polynomial combination of the two by clearing denominators in Bézout's identity. Since $p\mid G(q)$ and $p\to\infty$, eventually $p\nmid R(q)$. Equation (6) forces $|R(q)|\mid B$. But $\log |R(q)|=(\deg R)\log q+O(1)$ is a positive fraction of $H$, while $\log B=o(H)$. This contradiction proves the maximum bound in (1).

## 5. From components to the whole middle step

For each fixed even $c$, Section 3 of the spacing argument shows that the entire class in $D$ has log mass at most its largest component plus $o(H)$. Thus (1) follows by summing over finitely many classes. The first conclusion of (2) follows by bounding the log radical of the remaining classes by $(\log D)/K$, then letting $K$ increase. Here the other bases are $f$ and $p$, with $\log p=o(H)$. The second follows since $f^{a+1}-1=(f-1)s_f$ and the odd $s_f$ divides $N/E$.

Finally the mass of a four-step route via $q$ is at most $j\log p/\log P\le(h_q+\log I(q^c))/\log P$, where $I$ denotes abundancy. The sum of all extra log abundancies is at most $\log2$. Equation (1) therefore gives both probability assertions.

In particular, **any positive uniform lower bound** for
$\log\operatorname{rad}(f^{a+1}-1)/((a+1)\log f)$ on the relevant growing exponents would force a strict gap below $1/4$. The same would follow from a fixed positive lower bound on the share of the middle step carried by bounded exponents. Neither is proved here. Even such a gap would constrain one family of components and leave the general existence question open.
