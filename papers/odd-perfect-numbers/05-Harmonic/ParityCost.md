# How low parity rank forces repeated prime factors

**Jacob Sussman** · AI-assisted proof draft for review

Suppose $N$ is odd and perfect. Put $k=\omega(N)$, $\Omega=\Omega(N)$, $a_p=v_p(N)$ and let $E$ be the unique prime of odd exponent. Such a prime exists since $v_2(\sigma(N))=1$. Let $S$ consist of the primes of exponent two, including 3 if applicable. Let $T$ contain the other primes except $E$. Write $s=|S|$, $t=|T|$, $k=1+s+t$, and $\varepsilon={\bf1}_{a_3=4}$, taking $a_3=0$ when $3\nmid N$.

Use the [ordinary parity matrix](Kernels.md)
$$
  M_{pq}=v_q(\sigma(p^{a_p}))\bmod 2
      \quad(p\mid N,\ p\ne E,\ q\mid N)
$$
over $\mathbb F_2$. Write $r$ for its rank, $b$ for the rank of the columns in $S$, and $m=r-b$. Here $r$ measures independent square classes of divisor sums. [Escape, Theorem 10](Escape.pdf) uses the rational rank at primes outside a chosen subset. We do not identify those two ranks.

**Theorem.** Unconditionally,
$$
       \boxed{9\Omega\ge29(k-1)-24r+3-9\varepsilon .}                \tag{1}
$$
When $3\nmid N$ we also have
$$
       \boxed{3\Omega\ge11(k-1)-10r+4b+2 .}                         \tag{2}
$$
Thus if $r=o(k)$ on a hypothetical sequence with $k\to\infty$, the lower limit of $\Omega/k$ is at least $29/9$, or $11/3$ if 3 is absent. For unrestricted rank one can also use [Reserve](Reserve.md).

## 1. Valuations at a column basis

Select $b$ independent columns in $S$ and extend them to a basis with $m$ further columns. Every nonzero row hits at least one basis column. Furthermore rows vanishing on $S$ span a space of dimension at most $m$, since projection onto the selected columns preserves the row rank and all row dependencies.

All ordinary divisor sums are odd and supported on primes dividing $N$ by
$$
                 \prod_{p\mid N}\sigma(p^{a_p})=2N .
$$
Thus a zero row means a square divisor sum. By [Bugeaud and Mihăilescu, Theorem NL(i)](https://irma.math.unistra.fr/~bugeaud/travaux/PredaYann1.pdf#page=1), the only solutions of $(x^n-1)/(x-1)=y^2$ in integers $x,y>1$ and $n>2$ have $(x,n)=(3,5),(7,4)$. Since $n=a_p+1$ is odd for ordinary $p$, only $3^4$ can give a zero row.

The $r$ basis primes thus receive at least $s+t-\varepsilon$ copies. The remaining primes supply at least $2(s-b)+4(t-m)+1$ units of exponent. Indeed if $E$ was selected, one more prime of $T$ is left over than allowed by $t-m$. Therefore
$$
              \Omega\ge 3s+5t-2b-4m+1-\varepsilon .                \tag{3}
$$
Let $D_S,D_T$ consist of inputs from $S,T$, respectively, having an odd valuation at some prime in $S$. Write $d_S,d_T$ for their sizes. Every such input hits one of the first $b$ basis columns, and each such column receives at most two copies. Hence
$$
                           d_S+d_T\le2b .                            \tag{4}
$$

## 2. The rows with one outside copy

Let $w(p)$ count with multiplicity the factors of $\sigma(p^{a_p})$ outside $S$ for ordinary $p$. The total over ordinary inputs is at most $\Omega-2s$. Every row outside $D_S\cup D_T$ except the zero row contributes at least one.

For $p\in S$ put $F(p)=p^2+p+1$. Draw an arrow $p\to q$ if $q\in S$ and $q^2\mid F(p)$. Each vertex receives at most one arrow. Each endpoint $q$ is $1\bmod3$ since $v_3(F(p))\le1$ and the other primes dividing $F(p)$ are $1\bmod3$ by multiplicative order. In particular no vertex can send two arrows to the same endpoint, since the entire exponent available there is two.

Call a vertex in $S$ good when it is outside $D_S$, has $w(p)=1$ and sends at least one arrow. Write $B$ for the number of other vertices in $S$. Outside $D_S$ every prime from $S$ occurring in $F(p)$ has valuation exactly two. Thus among vertices outside $D_S$ with $w(p)=1$, the only ones counted by $B$ have $F(p)$ prime. Write $P$ for their number. Set
$$
  H=\sum_{p\in S\setminus D_S}\max(0,w(p)-2),
     \qquad e_D=\sum_{p\in D_S}w(p).
$$
The $B-d_S-P$ other vertices have $w(p)\ge2$. Thus the total from $S$ is $(s-d_S)+(B-d_S-P)+H+e_D$. Counting the copies outside $S$, including at least $t-d_T-\varepsilon$ from $T$, gives
$$
 B\le \Omega-3s-t+\varepsilon+2d_S+d_T+P-H-e_D.                    \tag{5}
$$

Let $U$ count good vertices not $1\bmod3$. Of the good vertices $1\bmod3$, write $V$ for the number sending just one arrow, $W$ for the number sending more. Thus $s=B+U+V+W$. Let $a'$ count arrows sent by the $B$ other vertices. Let $j$ count the primes $q\in S$ congruent to 1 modulo 3 receiving an odd valuation from some vertex in $D_S$. At most two inputs can use 3 if $3\in S$, so $j\ge d_S/2-1$. These $j$ primes cannot be arrow endpoints as each already receives a single copy. Counting arrows gives
$$
   U+V+2W+a'\le B+V+W-j,\qquad U+W\le B-j-a'.                       \tag{6}
$$

### Consecutive steps

If $x$ is counted by $V$ and $x\to y$, then $3\notin S$, since $v_3(F(x))=1$ and $x\notin D_S$. Thus $F(x)=3y^2$. If $y$ were good it would also be $1\bmod3$, giving $F(y)=3z^2$ with $z$ the product of its arrow endpoints. But then
$$
          (x+1)^2<9z^2=x^2+x+4+3y<(x+2)^2 ,
$$
since $x/\sqrt3<y<x$. This is impossible. In particular all $V$ endpoints are distinct vertices counted by $B$.

For these endpoints $y$ there are four possibilities.

* In $D_S$ they contribute at least one to $e_D$ because they send a copy to 3.
* Outside $D_S$ with $w(y)\ge3$ they contribute at least one to $H$.
* Those sending any arrow are covered by $a'$.
* Any still uncovered endpoint has $F(y)=3q$ with $q\notin S$ prime. Write $Q$ for the number of these endpoints.

This covers every endpoint since each sends 3 and cannot have $F(y)=3$. If $V=0$ we take $Q=0$. Therefore $V\le e_D+H+a'+Q$, and (6) yields
$$
                       s\le 2B-j+e_D+H+Q .                         \tag{7}
$$

We also have $P+Q\le m$. Indeed the $P$ rows give distinct unit vectors at primes $F(p)\ne3$. The $Q$ rows have a 1 at 3 and at their respective primes $q$. For $F(y)=3q$ here $7\le y<q$. Two such $y$ with the same $q$ would be distinct roots below it, so $y+y'+1=q$, impossible modulo 3. Also $q=F(p)$ is impossible since the roots below $q$ are $p,p^2$, and $y$ can equal neither. Thus the $P+Q$ rows are independent and vanish on $S$. Section 1 applies.

Substitute (5) into (7), use $j\ge d_S/2-1$ and drop nonnegative terms to obtain
$$
 \begin{aligned}
 2\Omega
 &\ge 7s+2t-\tfrac72 d_S-2d_T-2P-Q-1-2\varepsilon\\
 &\ge 7s+2t-7b-2m-1-2\varepsilon .                                  \tag{8}
 \end{aligned}
$$
Five times (3) plus twice (8) gives (1).

## 3. When 3 is absent

All inputs in $S$ are now $2\bmod3$, hence none sends any copies to $S$. Let $h$ count inputs in $S$ with $\Omega(F(p))\le2$. Each of these inputs is strictly below its largest target $q$ since $F(p)\le q^2$ and $p^2<F(p)$. No two have the same largest target since $p+p'+1=q$ would fail modulo 3. Also $F(p)$ is strictly between consecutive squares, so the largest target occurs to the first power. Ordering by largest target gives a triangular parity minor with diagonal ones, and $h\le m$ since the rows vanish on $S$.

These $S$ rows together supply at least $3s-2m$ copies outside $S$. The $T$ rows supply at least $t-d_T$, giving
$$
             \Omega\ge 5s+t-2m-2b.
$$
Add twice (3) with $\varepsilon=0$ to obtain (2). $\square$

## 4. Scope

For example, if $\Omega\le3k$, (1) forces $24r\ge2k-26-9\varepsilon$. Via the multiquadratic degree formula in [Kernels](Kernels.md), this gives an exponential lower bound in $k$ for the field degree in that range. The restriction still allows high rank, or many repeated factors. Neither (1) nor (2) bounds $k$.

The [checker](source/ParityCost-source/verify.mjs) verifies the linear identities, the rounding argument on sample Pell solutions and the finite examples independently of any height conjecture.
