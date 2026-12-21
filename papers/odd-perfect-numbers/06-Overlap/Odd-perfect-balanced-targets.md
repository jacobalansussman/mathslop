# Large prime powers shared with the divisor sum

Proof draft · 20 December 2026

## Main statements

Let $n>1$ be odd, $\sigma(n)\le2n$ and $4\nmid\sigma(n)$. Put $I(n)=\sigma(n)/n=U/D$ in lowest terms. Call a component $M=p^a\parallel n$ balanced if $v_p(\sigma(n))=a$, equivalently $p\nmid UD$. This includes every component of an odd perfect number.

**Elementary result for review.** If $p^2$ is balanced then
$$
\boxed{p^2<8(nD)^{18/41}.} \tag{1}
$$
In particular a balanced square forces $D>p^{41/9}/(8^{41/18}n)$. This controls large cancellations even with two different suppliers. If $a=1$, $M\ll(nD)^{2/5}$ by the same elementary method.

**Conditional result for review.** Assume the positive rational abc inequality at $1+1/1000$ as stated in Odd-perfect-component-bridge.md. Put $V=\prod_{q\mid U,\ q\nmid n}q$ and $L=\max(D,V^2)$. Then for *every* balanced component,
$$
\boxed{M\ll(nL)^{4/9}.} \tag{2}
$$
The constant is absolute, unevaluated and independent of the number and exponents of the primes. When $V^2\le 8D$ this gives $D\gg M^{9/4}/n$. In particular this holds in the fifth-power reduction where $U=2q^{2j}$ and $V^2\le 2U<4D$. For general inputs $L\le4D^2$. For odd perfect $N$ it gives $\max_{p^a\parallel N}p^a\ll N^{4/9}$, improving the exponent $11/24$ in our preceding abc draft. No algebraic exceptional set or multidimensional height hypothesis is used. This does not give the previous $0.41$ estimate on its more restricted domain.

For orientation, for a general input $M\sigma(M)\mid nU$ by coprimality and $D\sigma(n)=Un$, so $M^2<2nD$. The improvement here uses equality of the two valuations. Neither new estimate controls the product of many moderate components. The cubic and fifth-power denominator inequalities remain unresolved. No formal verification, independent review or priority claim.

## 1. Setting up an exact cancellation

Write $A=n/M$, $F_j(x)=1+x+\cdots+x^j$. Because $p\nmid F_a(p)$, balance means $\sigma(A)=ME$ with $E$ integral and coprime to $p$. Put $T=DE$. Then
$$
UA=T F_a(p),\qquad T<2nD/M^2,\qquad A\le ME\le MT. \tag{3}
$$
The last inequality uses $A\le\sigma(A)$. The second follows from $\sigma(A)\le2A$ with strict inequality since $A$ is a proper divisor.

A supplier is $w=r^b\parallel A$ with $\sigma(w)=m_w p^{k_w}$, $k_w\ge1$, $p\nmid m_w$. Let $B$ be the product of all nonsupplying components of $A$. We have
$$
\sum k_w=a,\qquad T=D\sigma(B)\prod m_w.
$$
The gap $I(n)-I(B)$ is positive and at least $1/(DB)$. Multiplicativity and $1-1/I(q^j)<1/q$ give
$$
1/(DB)\le2(1/p+\sum_w 1/r). \tag{4}
$$
The gap argument also applies to any smaller retained block of full components, adding the removed bases to the sum. In particular $\min(p,\min_w r)\le2(a+1) DB$. We use this bound only in bounded exponents.

For a supplier abbreviate $k=k_w$, $m=m_w$, $z=(1-r)m$ and $G=\gcd(r^b,F_a(p))$. Then
$$
zp^k=1-r^{b+1},\quad r^b\mid T G,\quad r^b\mid (T/m)G. \tag{5}
$$
The second follows from (3) prime by prime, and the last uses $m\mid T$, $r\nmid m$. Retaining the division by $m$ here is important.

For $a=1$, either $p\le4T$ or $rm\le4T$ by (4). In the latter case $G\mid z+1$ since $p\equiv-1\pmod G$. Thus $pm<3r^b/2\le3T|z+1|/2\le6T^2$. Now (3) gives the asserted exponent.

## 2. Square targets, without abc

We prove $p^5\le2^{50}T^9$. It suffices to consider $T<p/16$, so $p>16$. Choose the supplier with smallest base $r$. By (4), $r\le6 DB$ and $rm\le6T$. Since $p^2+p+1\equiv0\pmod G$, we have $p^3\equiv1\pmod G$. As $k$ is 1 or 2, $z$ is congruent to $p^2$ or $p$ respectively, so $G\mid z^2+z+1$. By (5) and $z\le-2$,
$$
p^k m<3r^b/2\le(3/2)(T/m)(rm)^2,\qquad p^k<(3/2)T r^2. \tag{6}
$$
If $k=2$, this gives $p^2<54T^3$ and suffices. Hence $k=1$ and there is exactly one further supplier, say $s^c$, $s>r$.

**Small exponents.** If $b=1$ then $p\le r+1\le6T+1$, impossible. If $b=2$ then $r^2>2p/3$ and $r<p/4$ because $r^2<mp\le Tp$. Consider $s^c$.

* If $c=1$, then $s\ge2p-1$ and $s\nmid T$. Equation (3) forces $s\mid F_2(p)$. The quotient is $-1$ modulo $p$ since $s\equiv-1\pmod p$, so $F_2(p)\ge(2p-1)(p-1)>F_2(p)$.
* If $c=2$, then $s<p/4$ also. Both $s,r$ are distinct roots of $X^2+X+1$ modulo $p$, which forces $s+r+1\equiv0\pmod p$ despite $0<s+r+1<p$.
* Otherwise $c\ge4$ by parity, so $T\ge\sigma(s^c)/p>r^4/p>4p/9$.

These contradictions exclude $b=2$. Exponent 3 is impossible because $4\nmid\sigma(n)$. If $b=5$, $p$ divides one of $r+1,r^2+r+1,r^2-r+1$ by factoring $F_5(r)$. Thus $p\le3r^2/2$ and $T\ge m>2r^3/3$, impossible here.

**Fourth powers.** Put $d=v_r(T)$. For $d\le1$, (5) gives $r^3\mid z^2+z+1$. Then $j=(m^2+m+1)/r$ is integral and
$$
0\equiv (z^2+z+1)/r=j-2m^2-m+rm^2\equiv j+m+2\pmod r.
$$
Consequently $m\ge r/4$. Otherwise $r\ge5$ and $0<j+m+2<5r/16+9/4+1/r<r$. Hence $r^2\le24T$ and $p<6r^3$. If $d\ge2$ and $G=1$, use $r^4\mid T$ and $p<3r^4/2$. Otherwise $r\mid m^2+m+1$ gives $m\ge\sqrt{r/3}$, whence $T\ge r^2m\ge r^{5/2}/\sqrt3$ and $p<3r^4/2$. All these bounds imply $p^5\le2^{50}T^9$.

**Remaining exponents.** For $b\ge6$ we have $r^7\le r^{b+1}<rmp\le6Tp$. Raise (6) to the seventh power to get $p^5<(3/2)^7 36T^9$. This completes the elementary proof. Squaring $p^5\le2^{50}T^9$ and using (3) gives $M^{41}<2^{118}(nD)^{18}$, proving (1).

## 3. The special prime and a short congruence

Now $a\ge4$. Write $\lambda$ for the prime occurring to exponent 1 in $A$, or 1 if there is none. There can be only one odd exponent overall. Set
$$
P=\prod_{r^b\parallel A,\ b\ge2}r^{b-2},\qquad
\operatorname{rad}(A)^2=A\lambda/P.
$$
For $\delta=1/1001$, abc on $1+(p^{a+1}-1)=p^{a+1}$ gives
$$
p^{a-1-(a+1)\delta}\ll\operatorname{rad}(F_a(p)).
$$
Here a point of care is that $F_a(p)$ divides $UA$, and $U$ need not equal 2. Since $p\nmid U$, primes dividing $U$ but not $A$ contribute exactly $V$ to the radical of $UA$ outside $A$. Define $W=EL\ge T$. Then $V^2 A\le V^2 ME\le MW$. Squaring gives the key inequality
$$
p^{a-2-2(a+1)\delta}P\ll W\lambda. \tag{7}
$$
We aim for $W\gg p^{a/4}$. If $\lambda\le W$ and $a\ge5$ this follows at once since $a/2-2\ge2(a+1)\delta$.

If $\lambda\le W$ and $a=4$, assume $W<p$ or we are done. For $\lambda\le p^{3/4}$, (7) suffices. Otherwise $\lambda$ is a nonsupplier, since $\lambda$ is odd and $\lambda+1<2p$. Retain $B/\lambda$ in the gap argument. Then the minimum of $\lambda,p$ and the supplier bases is at most $12D B/\lambda\le12 W/\lambda<12p^{1/4}$. For large $p$ this is a supplier $r$ of exponent at least 2, so $P\ge r^b/r^2\gg p^{1/2}$ by $r^b>2p/3$. Now (7) gives the claim. Bounded $p$ at this fixed $a$ is absorbed in the constant.

**Suppose $\lambda>W$.** Then $a$ is even. Equation (3) forces $\lambda\mid F_a(p)$ since $\lambda\nmid T$, and $\lambda$ supplies $p$ since otherwise $\lambda+1\mid T$. Write
$$
\lambda=u p^t-1,\quad u\mid E,\quad 1\le t\le a,\qquad
d=F_a(p)/\lambda.
$$
We claim $3t<a$. It suffices to handle $t\ge2$ since $a\ge4$. From $(p-1)d\lambda=p^{a+1}-1$ we have $(p-1)d=w p^t+1$ with $w$ a positive odd integer. Since $u$ is even and at least 2, the product of these two factors exceeds $p^{2t}$. Thus $2t\le a$ and
$$
p^{a+1-2t}=uw+(u-w)/p^t.
$$
In particular $u\equiv w\pmod {p^t}$. Write $x=\min(u,w)$ and $J=|u-w|/p^t\ge1$. The right side becomes $x^2+J(xp^t\pm1)$, with minus possible only for $x=u\ge2$.

If $3t\ge a$ the left side is at most $p^{t+1}$. Thus $x<p$ (substitute $x\ge p$), $J<p$ (the multiplier of $J$ exceeds $p^t$), and $a+1-2t\ge t$. Reducing modulo $p^t$ forces $x^2\pm J=0$ since $x^2+J<p^2\le p^t$. Only minus is possible, giving $x^3=p^{a+1-3t}$ with $x\ge2$ and the exponent 0 or 1. This is impossible. The claim follows.

## 4. The remaining supply patterns

Write $C=W/u$. Then
$$
C\ge D B\prod_{r^b\ne\lambda} m_{r^b},
\qquad W^2\gg p^{a-2-t-2(a+1)\delta}P C. \tag{8}
$$
The product is over the other suppliers. This follows from (7) by $\lambda<up^t$. For $a\ge12$, the exponent on the right is at least $a/2$ since $t\le(a-1)/3$ and $a/6-5/3-2(a+1)\delta>0$.

For $a=6,8,10$, $t\le a/2-2$. There is a supplier other than $\lambda$ since $t<a$. Let $r$ be the least such base. Then $C\gg\min(p,r)$ by (4) since $\lambda>p$. If $r\ge\sqrt p$ this gives $PC\gg\sqrt p$. Otherwise $PC\gg r^{b-1}\gg\sqrt p$ because $r^b>2p/3$, $b\ge2$. This absorbs the $2(a+1)\delta$ loss in (8).

For $a=4$, we have $t=1$. It suffices to consider $W<p/16$, so each supplier cofactor is less than $p/16$. The other suppliers all have even exponent and their contributions $k$ sum to 3. We require $PC\gg p^{1+10\delta}$ in (8), or a direct lower bound on $W$. A supplier of exponent at least 4 contributes at least $(2p^k/3)^{1/2}$ to $P$. For the smallest other supplier $r^b$ of exponent at least 4, **if its base is also smallest among all other suppliers and below $p$**, the factor $DB$ from (4) raises this contribution to $\gg r^{b-1}\gg p^{3k/4}$.

* **Partition $3$.** If the supplier is a square its base exceeds $p$ for large $p$, so $C\gg p$. In this case $u\gg p^{1/3}$ as shown below, giving $W\gg p^{4/3}$. For higher exponents $P\gg p^{3/2}$ suffices.
* **Partition $1+1+1$.** At most one is a square, since the bases of any two such squares would both be less than $p/4$ and distinct roots of $X^2+X+1$ modulo $p$. At least two have exponent at least 4. Each such base is less than $\sqrt p$ since $r^b<m_w p<p^2/16$. A square supplier has base greater than $\sqrt{2p/3}$, and each higher base is less than $\sqrt p/2$, so the smallest base has higher exponent. Thus $PC\gg p^{3/4+1/2}$.
* **Partition $2+1$.** If the double supplier has exponent at least 4, it gives $P\gg p$. If the single supplier is also higher we gain $p^{1/2}$ from it. If it is a square its base exceeds $\sqrt{2p/3}$. The double supplier either has base at least $\sqrt{2p/3}$ too, giving $C\gg\sqrt p$, or is smallest and contributes $\gg p^{3/2}$ together with $DB$.
* Suppose instead the double supplier is $s^2$, with $F_2(s)=v p^2$. Then $s>p$ since $F_2(p-1)<p^2$. Thus $s\nmid T$ and $s\mid F_4(p)$ by (3). Modulo $s$, $v p^2\equiv1$ and $p$ has order 5 since $s>5$. Hence $v$ has order 5 too, giving $s\mid F_4(v)$. Therefore $\sqrt{2v/3}\,p<s\le5v^4$, so $v\gg p^{2/7}$. This factor is available in $C$ in addition to $DB$. If the single supplier is higher, its base is the smallest and $PC\gg p^{3/4+2/7}$, sufficient since $1/28>10\delta$. If the single supplier is a square, $DB\gg\sqrt p$. In this last case $W=uC\gg p^{1/3+1/2+2/7}$.

In the two direct estimates, $u\gg p^{1/3}$ follows from $\lambda\mid F_4(p)$ and $up\equiv1\pmod\lambda$. Indeed $\lambda\mid F_4(u)$, so $up-1\le5u^4$. This completes the fourth-power case. In every case $W\gg M^{1/4}$, including the elementary low exponents by $W\ge T$. Finally $W<2nL/M^2$ gives (2).

## 5. A restriction on every square component of a counterexample

The elementary result also applies to the search when balance is not known in advance. If $p^2\parallel n$ is unbalanced then $p\mid UD$ and $p\le U$ or $p\le D$, so $p<2D$. Write $R=\operatorname{rad}(n)$, which is at least $p$. The consequences below need no abc hypothesis and no restriction on the reduced numerator.

* For any failure of $n\le10^{16}R D^3$, every exact square component satisfies $p^2<n^{6/11}/20$. Indeed, if balanced, (1) gives $(p^2)^{44}<8^{41}n^{24}/10^{96}$ by substituting $D^{18}<n^6/(10^{96}p^6)$. If unbalanced, $p^4<8n/10^{16}$.
* For any failure of $n\le10^{22}R D^5$, every exact square component satisfies $p^2<n^{54/107}/9$. Raise (1) to power 205 and substitute $D^{90}<n^{18}/(10^{396}p^{18})$ to obtain $(p^2)^{214}<8^{205}n^{108}/10^{396}$. If unbalanced, $p^6<32n/10^{22}$.

These tests exclude a single sufficiently dominant square, with no claim that such a square has to exist.

## 6. Verification scope and further questions

Run `python verify_balanced_targets.py`. The checks cover the power comparisons, 160 lifted congruences, 147,644 valuation patterns, and 8,819 actual balanced square targets in deficient numbers, including 8,728 with two suppliers. The examples were generated from small suppliers for a local test. They are not a range search. No cubic counterexample follows. The earlier verify_component_bridge.py and verify_overlap.py also passed again. The earlier bridge proof was checked for its use of $\sigma(M)\mid 2A$ in the perfect case. For the generalization it is essential to retain $V$ in (7).

The next problem is simultaneous control. For a deficient $n$ with $U=2q^{2j}$, $q\nmid n$, every prime of $n$ outside $D$ is balanced. The product of the bases which are not balanced divides $D$, but those bases may occur to high powers. A proof for one balanced component at a time does not prevent the repeated factors of $n$ from being spread over many components. A next step is to track the gaps in (4) jointly for targets sharing the same suppliers, without charging the same $D$ separately for each target. No new implication for Ore's conjecture is asserted.
