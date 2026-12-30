# Integer weights for square and sixth-power components

**Jacob Sussman** · AI-assisted proof draft for review

**Theorem 1.** Suppose $N$ is odd and $\sigma(N)=2N$. If every positive even exponent is either 2 or 6, the largest entry in the primitive positive integer weight vector of its prime divisor graph is **at least five**.

The proof uses [the least-prime computation](Lengths37.md) and the cut identity of [Integer weights in the prime divisor graph](Weights.md). First we give a separate strengthening for weights in a narrow range. Neither result supplies an upper bound on the weights.

## 1. A restriction independent of the largest weight

Write $S_a(p)=1+p+\cdots+p^a$ and $a_p=v_p(N)$. Let $E$ be the Euler prime of odd exponent $\alpha$, and call square bases A and sixth-power bases B. By the cited computation and congruences every prime exceeds 1,000, A primes are $-1\bmod3$, B primes are outside $1\bmod7$, and $E\equiv\alpha\equiv1\bmod12$. The odd prime factors of $S_2(p)$ at A are $1\bmod3$ and those of $S_6(q)$ at B are $1\bmod7$ by their orders. Each ordinary row therefore sends to the opposite type or to $E$.

For primes in the support write $M_{pq}=v_q(S_{a_p}(p))$. Take the positive integer solution of

$$
 \sum_q M_{pq}w_q=a_pw_p
$$

with relatively prime entries. Existence and uniqueness are proved in [Weights](Weights.md). Write $m=\min w_p$, $W=\max w_p$, $x_p=p^{1/w_p}$ and $g_p=\log(S_{a_p}(p)/p^{a_p})$. Thus $0<g_p<1/(p-1)$ and $\sum_p g_p=\log2$. We call each occurrence of $q$ in the row at $p$ a copy supplied by $p$. The total weight of a product counts copies with multiplicity. The odd part of a row has total weight $a_p w_p$.

**Proposition 2.** If $W<2m$ then $(E+1)/2$ is a B prime and no B row supplies $E$. If $a,b$ count A and B, and $\ell$ counts A rows with at least three prime factors with multiplicity, then

$$
         a\ge2b,\qquad \ell\ge b-1,\qquad
    \sum_{\text{such A rows }p}\log p>2\sum_{q\in B}\log q-\log E .
$$

**Proof.** The largest $x$ is at $E$. The complementary factor $S_\alpha(E)/(E+1)$ is at least $E^{\alpha-1}$, so its weight is at least $(\alpha-1)w_E$. This leaves weight at most $w_E<2m$ for $(E+1)/2$, forcing it to be prime. It is $1\bmod3$, hence B. It is not $1\bmod7$, so neither is $E$. This excludes every B supply to $E$.

Each B row consists of an even number of A copies by reduction modulo 3. At least four are needed since $2W<6m$. Thus $2a\ge4b$. Also $\prod_{q\in B} q^6<\prod_{q\in B}S_6(q)\le\prod_{p\in A}p^2$. Each A row with at most two prime factors can be matched to a different larger B or Euler prime, by (5) of [Weights](Weights.md). This gives both bounds on the remaining A rows. $\square$

## 2. Preparations for the bound of five

Assume for the rest of the proof $W\le4$. By Proposition 1 of [Weights](Weights.md) we have $\alpha=1$, since otherwise $w_E>\log_2 E$. We use subscripts for weights, so $A_3$ is an A prime of weight three. Every B prime receives an A copy since six copies from the Euler row would cost at least six. Thus all B primes are $1\bmod6$. Every A prime is $5\bmod6$. All $A_3,A_4$ and all but at most one $A_2$ are $1\bmod7$. Indeed, failing this would require both copies from the Euler row of weight at most four. Every B row sends an even number of A copies since $S_6(q)\equiv1\bmod3$.

For $T<x_E$, the cut identity is

$$
 \sum_{x_i\le T} g_i =
 \sum_{x_i\le T<x_j} M_{ij}w_j\log(x_j/T)
       +\sum_{x_j\le T<x_i} M_{ij}w_j\log(T/x_j). \tag{1}
$$

Either one-sided limit can also be used. A supplier $p$ of a target $q$ of at least its own weight has $p<2q$ by (3) of [Weights](Weights.md). Also, writing $X_0=\min x_i$, the Euler row gives $E+1\ge2X_0^{w_E}$.

**A suppliers below twice the target.** For a B prime $q$, all A suppliers $p<2q$ together supply at most one copy. In fact $S_2(p)<4q^2$, and a multiple of $q^2$ would be $q^2$ or $3q^2$ by parity. The first is impossible since $S_2(p)$ lies strictly between consecutive squares, and the second is excluded modulo 3. Distinct such suppliers cannot have the same residue modulo $q$ by parity. Opposite roots would give $p+p'+1=q$ or $3q$, impossible modulo 3.

Consequently $B_4$ is impossible, since even the Euler row could add at most one copy to it. We will use the following further observation. Suppose every supplier of a $B_3$ prime $z$ is ordinary and has its $x$ in $[U,V]$, with $V^3<2z$ and $V^4-U^4<42z$. All A suppliers of weight at most three give at most one copy together. The $A_4$ suppliers lie in one residue class modulo 42 and two classes modulo $z$, so there are at most two, each giving at most two copies by weight. This supplies at most five copies, impossible.

**Two elementary separations.** For $p$ of type A, $S_2(p)$ cannot be the cube of a prime. Indeed if it were $q^3$, then $q<p$ and $q^3\equiv1\bmod p$, forcing $q\equiv1\bmod p$ as $3\nmid p-1$. Also $S_6(q)$ is not square for $q>1000$. With $P=16q^3+8q^2+6q+5$ we have

$$
           0<256S_6(q)-P^2=140q^2+196q+231<2P+1 .
$$

## 3. Cuts near the minimum

All finite decimals in estimates represent rational numbers. If $u=X_0$ and $u+s<x_E$, put $G(T)=u\sum_{x_i\le T} g_i$. For $k=2,3,4$ use respectively $(b_k,c_k)=(7,6),(6,6),(1,1)$. The contribution of weight $k$ to $G(u+s)$ is bounded above by

$$
 \frac{u}{u^k-1}\left(b_k+c_k\frac{k s(u+s)^{k-1}}{42}\right). \tag{2}
$$

Indeed the possible labels have at most five B classes and one A class modulo 42, plus one possible exceptional $A_2$. Weight four has only the A class. Each class gives at most one plus the interval length divided by 42. For fixed $s$ the bound decreases with $u$, as seen by dividing by $u^k$.

At a minimum $x_i=u$ each outgoing copy satisfies $0<w_j\log(x_j/u)\le g_i$. The Euler prime cannot occur since $E/u^{w_E}\ge 2-u^{-w_E}$ and $u>1000^{1/4}$. Equal weights are impossible by the gap of at least two between odd primes.

Suppose first the minimum is at an A prime $p$ of weight $k\ge2$. For a child $q$ of weight $j$ dividing $k$, the integer $q^{k/j}-p$ is positive and at most $p((p/(p-1))^{k/j}-1)<5$. But $q$ divides $S_2(p)$ and hence $S_2(p-q^{k/j})$, a positive integer at most 13. Thus such a child is impossible. For $k=2$ only weight three remains and it cannot sum to four. For $k=3$ only weight two remains. These primes are between $p^{2/3}$ and $p^{2/3}p/(p-1)$, so are all equal, contradicting the cube separation. For $k=4$ only weight three remains and cannot sum to eight.

**Minimum at a $B_3$ prime $z$.** Here $u>10$. We have $u+1.7<x_E$ since $1.17^4<1.9$. At most one weight-one prime occurs in this interval by parity. Formula (2) at $s=1.7$, plus $u/(u-1)$, gives $G(u+1.7)<3.72$ by substitution at 10. A supplier above the cut would cost at least $3u\log(1+1.7/u)\ge 5.1/1.17$ in $G$, impossible. Thus all suppliers lie in the interval. The observation for $B_3$ applies since $(u+1.7)^3<2u^3$ and $(u+1.7)^4-u^4<42u^3$.

**Minimum at a $B_2$ prime $r$.** Here $u=\sqrt r>\sqrt{1000}$. Take $T=u+2.9/u$, below $x_E$ by the Euler bound. No weight-one prime occurs below this cut, since its square would exceed $r$ by a positive multiple of six and $T^2<r+6$. There are at most two weight-two labels, including $r$, by their residues modulo 6. Therefore

$$
 r\sum_{x_i\le T}g_i
 \le\frac{2r}{r-1}+
 \sum_{k=3,4}\frac{u^2}{u^k-1}
       \left(b_k+c_k\frac{k(2.9/u)T^{k-1}}{42}\right)<3.8.
$$

Each term decreases with $u$, so substitution at $u=\sqrt{1000}$ suffices. No $B_3$ prime $z$ has $x_z\le u+0.7/u$. A supplier above $T$ would cost at least $3(2.9-0.7)/(1+2.9/r)>3.8$ in this scaled cut. For suppliers below $T$ the observation for $B_3$ applies with $[u,T]$.

Every child $a$ of $r$ is therefore $A_3$ or $A_4$ since weight one and equal weight are excluded. The product of its outputs divided by $u^{2w_a}$ is at most $\exp(2g_r+g_a)<1+2.1/r$. No output can be a larger $B_2$ since that alone gives a factor at least $1+6/r$. A $B_1$ would give at least $\sqrt{1+6/r}$, and a $B_3$ more than $(1+0.7/r)^3$. The Euler bound excludes $E$. This leaves $S_2(a)=r^{w_a}$, impossible by the square and cube separations.

## 4. Both remaining cases have weight one

We now have $u>1000$ and $x_E>u+20$ by the Euler bound. For $u$ at $B_1$, the only weight-one prime through $u+2.5$ is $u$, by residues modulo 6. For $u$ at $A_1$, at most two weight-one primes occur through $u+3.2$. Adding $u/(u-1)$ per such label to (2), using $u=1000$ as the upper estimate, gives

| Minimum type | $s$ | Upper bound for $G(u+s)$ |
|---|---:|---:|
| $B_1$ | 1.3 | 2.07 |
| $B_1$ | 2.5 | 3.05 |
| $A_1$ | 3.2 | 4.62 |

There is no $B_3$ label with $x\le u+1.3$ in the first case or $x\le u+1.5$ in the second. Indeed a supplier above $u+2.5$ or $u+3.2$ respectively would cost at least $3\cdot1.2/1.0025$ or $3\cdot1.7/1.0032$ in the corresponding cut. For suppliers below it the observation for $B_3$ applies with $[u,u+3.2]$.

**Minimum at a $B_1$ prime $q=u$.** The children have weights at least two, total weight six, and even count. Thus they have weights $3,3$ or $2,4$. They are distinct since $S_6(q)$ is not square. Choose the smaller $A_3$ label $t$ in the first case and the $A_4$ label $t$ in the second. Respectively,

$$
 q^3<t<q^3+0.51q^2,\qquad q^4<t<q^4+1.002q^3,
$$

by $S_6(q)<q^6 q/(q-1)$ and the lower bound $q^2$ for the $A_2$. Thus $x_t<q+0.26$. Its second supplier must have $x\le q+1.3$, since a copy from above that cut costs at least $3\cdot1.04/1.0013>2.07$. Hence the second supplier is a $B_2$ prime $r$ with $q^2<r<(q+1.3)^2$.

Both $q$ and $r$ have order seven modulo $t$. Thus $r\equiv q^k\bmod t$ for some $1\le k\le6$. For $k\le w_t$ the two positive integers are different and smaller than $t$. For $k=6$, $qr-1$ is even, positive and smaller than $2t$, impossible. Similarly $k=5$ for $A_4$ is excluded by $q^2r-1$. For $A_3$ the remaining possibilities $4,5$ are excluded respectively by

$$
 q-1<\frac{q^4-r}{t}<q,\qquad
 q-1<\frac{q^2r-1}{t}<q+3 .
$$

These bounds follow by inserting the stated endpoints for $r,t$. In the second interval the quotient, if integral, would be a multiple of six since $q,r\equiv1\bmod6$. No such multiple lies there.

## 5. Minimum at an $A_1$ prime

Write $p=u$. Then $q=S_2(p)$ must be a single $B_2$ prime. Two $B_1$ primes would give at least $(p+2)^2$. Let $r$ be the smallest $B_2$ prime and $X=\sqrt r$, so

$$
                     p<X\le\sqrt q<p+0.501 .
$$

Every B label has $x\ge X$. We first locate the other labels relative to $X$.

**Gap for $A_2$.** Every $A_2$ prime $a$ has $x_a>X+0.85$. Suppose otherwise. The output of $a$ has weight four. A copy of $E$ alone raises the product to at least $p^4(2-1/p)$, impossible. A $B_1$ and a $B_3$ together would give at least $(p+2)(p+1.5)^3>(X+0.85)^4+(X+0.85)^2+1$. Otherwise the output can be grouped into two odd products $b,c$ of weight two, each at least $r$ and equal to 1 modulo 6. Then

$$
 b+c-2a-1=\frac{(b-c)^2+3}{b+c+2a+1}
$$

is positive and $3\bmod6$. Thus $(b-c)^2\ge 12r-3$ and

$$
 S_2(a)\ge r(r+\sqrt{12r-3})>(X+0.85)^4+(X+0.85)^2+1 ,
$$

again impossible.

**The other A labels.** For every $A_3$ or $A_4$ prime $a$, we have $S_2(a)\ne r^{w_a}$ by the cube and square separations. Every possible output label $j\ne r$ has $(x_j/X)^{w_j}\ge1+6/r$, using the gap of six for $B_2$, the bounds $p+2,p+1.5$ for $B_1,B_3$ on their $x$ scale, and the Euler bound. Therefore

$$
 w_a\log(x_a/X)\ge\tfrac12(\log(1+6/r)-g_a)>2/r .
$$

Here $g_a<1/(p^3-1)$. All labels other than $p$ now have $x\ge X$.

**The row at $r$.** It must send to $p$, since each alternative child would contribute more than $2/r$ to the sum of $w_j\log(x_j/X)$ while $g_r<2/r$. Thus $p\equiv1\bmod7$ and $r<q$, since $q\equiv1\bmod p$ gives $S_6(q)\equiv7\bmod p$.

If $r$ sends $m_0$ copies to $p$, then $m_0=1$ or 2. The remaining children, counted with multiplicity, satisfy

$$
 \sum_{j\ne p}w_j\log(x_j/X)=g_r+m_0\log(X/p)<1.004/p .
$$

This excludes $E$, other $A_1$ primes (at least $p+6$) and all $A_2$ by the gap just proved. The remaining weight $12-m_0$ consists of threes and fours with an even total number of A copies including $p$. The only possibility is one $p$, one $A_3$ and two $A_4$ copies.

**Two targets close together.** Let $y$ be the second smallest $B_2$ prime, which exists since $r<q$. Put $d=\sqrt y-X$. In the output of each of the three non-$p$ children $a$ just found there is a prime other than $r$. Its contribution on taking logarithms relative to $X$ is at least $2\log(1+d/X)$, also for a $B_1$ since $p+2>(X+d)^2/X$ by $y\le q$. Therefore $2w_a\log(x_a/X)+g_a\ge2\log(1+d/X)$. Summing over the three children gives

$$
 3\log(1+d/X)\le g_r+\log(X/p)+\frac{1.5}{p^3-1}.
$$

Multiplying by $p$ and using $X+d<p+0.501$ gives $3d/1.000501<0.50201$, so $d<0.168$.

For $0\le s\le0.85$ only $p,B_2,A_3,A_4$ can occur at or below $X+s$. Apart from $p$ their $x$ values are at least $X$. By the same residue count as in (2),

$$
 G(X+s)\le \frac p{p-1}+
 \sum_{k=2}^4 \frac{b'_k p}{p^k-1}
 \left(1+\frac{s k(p+1.351)^{k-1}}{42}\right)
 <1.01+0.42s,\qquad (b'_2,b'_3,b'_4)=(5,1,1). \tag{3}
$$

The coefficient and constant estimates follow by substitution at 1,000 after separating the terms linear in $s$.

## 6. At most two low labels of type $A_4$

Take any $A_4$ prime $h$ with $t=x_h-X\le0.38$. Both suppliers have $x\le X+0.8$, since a copy from higher up would contribute at least $4\cdot0.42/1.001301$ to $G(X+0.8)$, greater than the bound (3). Thus both are $B_2$.

**They must be the same prime.** Otherwise take distinct suppliers $v,u'$ with $u'\equiv v^k\bmod h$, $1\le k\le6$, by order seven. The case $k=1$ is excluded by size. For $k=2,4,6$ respectively the integers $v^2-u'$, $(u')^2-v$, $vu'-1$ are even, positive and less than $2h$, so cannot be multiples of $h$. Interchanging the suppliers if necessary now gives $k=3$.

Write $D=u'-v$, so $6\mid D$ and $6\le |D|<1.602p$. The integers $(u')^3-v^2$, $v(u')^2-1$, $v^3-u'$ are divisible by $6h$, by reduction modulo $h$ and modulo 6. Taking them with coefficients $2,-3,1$ gives

$$
          H=3vD^2+2D^3-2v^2-u'+3 .
$$

We have $-2.1<H/h<5.8$ by $p^2<v,u'<(p+1.301)^2$, $p^4<h<(p+0.881)^4$ and the bound on $D$. Thus $H=0$. As a quadratic in $v$ after writing $u'=v+D$, this has discriminant

$$
 \Delta=9D^4+16D^3-6D^2-8D+25.
$$

It cannot be a square. In fact with $L=3D^2+8D/3$ integral, $(L-3)^2<\Delta<(L-2)^2$. The two differences $\Delta-(L-3)^2$ and $\Delta-(L-2)^2$ are respectively $44D^2/9+8D+16$ and $-10D^2/9+8D/3+21$, of opposite signs for $|D|\ge6$.

**A repeated supplier also supplies $p$.** Let the repeated supplier be $v$ and put $\beta=x_v-X\le0.8$. The cut immediately below $x_v$, or the trivial inequality if $\beta\le t$, gives

$$
 8(\beta-t)\le1.001301(1.01+0.42\beta),\qquad
 \beta\le (8t+1.012)/7.579.
$$

After removing $h^2$ from the row at $v$ the remaining weight is four. For these remaining children,

$$
 p\sum_j w_j\log(x_j/X)
 \le 12\beta-8t/1.000881+0.00101<3.38 .
$$

This uses $p g_v<p/(p^2-1)$ and the preceding bound for $\beta$, with the resulting linear expression maximized at $t=0.38$. Unless $v$ supplies $p$, the remaining contributions are all nonnegative and the bound excludes $E$ and other $A_1$ labels. A single $A_4$ would give an odd number of A copies. Two $A_2$ would cost at least $3.4/1.001351>3.38$. This proves the assertion. Since $p$ can take only two copies, and any $v$ can supply two copies of at most one $A_4$ prime, there are at most two such $h$.

## 7. The last cut

Fix $V=r$ or $y$. Count suppliers of $V$ at or below $T=X+0.38$. By Section 5 they can only be $p$, members of $A_3$ or members of $A_4$.

* At most one distinct $A_3$ supplies $V$ below this cut. Two in the same root class modulo $V$ would differ by at least $6V$, exceeding the width $(p+0.881)^3-p^3$. For two in opposite classes, $n=(a+a'+1)/V$ is $5\bmod6$ and $2p-3<n<2p+6$ since $p^2<V\le q$. Thus $n=2p+1$. Reducing modulo 7 gives $3V\equiv3\bmod7$ since $a,a',p\equiv1\bmod7$. This is excluded at B.
* Among these $A_3,A_4$ suppliers, at most one supplies more than one copy. Two such labels are equal or opposite roots modulo $V^2$, by unique lifting of the two roots. For distinct $A_4$ labels the same class is impossible by width, and opposite classes would give $h+h'+1=2V^2$ by size. This forces $V^2\equiv5\bmod7$, impossible. For an $A_3$ and an $A_4$ the two possibilities are $h-a=V^2$ and $h+a+1=V^2$, both impossible modulo 3. Here the sizes follow from $p^k<a_k<(p+0.881)^k$ for any such label $a_k$ and $p^2<V\le p^2+p+1$.
* A single supplier gives at most three copies, since four would force a square $S_2(h)=V^4$.

Together with Section 6 these facts bound the number of copies supplied by $A_3,A_4$ below the cut by $1+1+3=5$. The extra supplier $p$ is possible only at $V=q$. In that case even a double copy from $A_3,A_4$ is impossible. Indeed the roots of $S_2$ modulo $q^2$ are represented by

$$
      z=p+q(q+2p+1)/3,\qquad q^2-1-z .
$$

The quotient is integral since $3\mid p+1$, and substitution uses $(2p+1)^2=4q-3$. Both representatives are strictly between $q^2/4$ and $3q^2/4$. But $A_3$ labels in the interval are smaller than $q^2/4$, and the $A_4$ labels are between $3q^2/4$ and $5q^2/4$.

Thus **each** of $r,y$ requires at least one incoming copy from above $T$. Applying (1) to these two contributions alone gives

$$
 G(T)\ge 2p\log(T/X)+2p\log(T/(X+d))
 \ge\frac{2\cdot0.38+2(0.38-0.168)}{1.000881}
 >1.1696 .
$$

This contradicts (3), proving Theorem 1. $\square$

## Scope

The weight is the integer coordinate of a stationary vector, distinct from the exponent of a prime. The bound leaves all possibilities with larger weights to be studied. The proof uses finite computation only through [the earlier least-prime result](Lengths37.md). This draft has not been peer reviewed or formally verified.
