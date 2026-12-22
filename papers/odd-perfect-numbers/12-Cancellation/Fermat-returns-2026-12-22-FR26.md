# Distinct Fermat returns and a two-unit gap in simultaneous cancellation

**FR26 · 22 December 2026 · Jacob A. Sussman’s odd-perfect-number project**  
AI-assisted proof draft for independent review

[Cancellation series and earlier proofs](https://github.com/jacobalansussman/mathslop/tree/main/papers/odd-perfect-numbers/12-Cancellation/) · [Standalone checks](verify_FR26_20261222.py) · [Expected output](Fermat-returns-2026-12-22-FR26.log)

## Result and scope

Suppose $N$ is odd and $\sigma(N)=2N$. Write $S$ for its prime support, $a_x=v_x(N)$, $n_x=a_x+1$, and $G_n(x)=1+x+\cdots+x^{n-1}$. A target is **shared** if at least two distinct rows $G_{n_x}(x)$ supply it. Write $F$ for the shared primes $f$ with $f-1$ a power of two, and $M$ for all other shared primes.

[RC22](Reciprocity-cuts-2026-12-22-RC22.md) gave the nonnegative integer

$$
\Delta=1+\sum_{r\in M}(a_r-1)-|F|.
$$

**Theorem.** The following bounds hold without a hypothesis on Fermat primes or an exponent cutoff.

$$
\boxed{\Delta\ge2,\qquad |F|\le\sum_{r\in M}(a_r-1)-1.} \tag{1}
$$

In addition, putting $A=\sum_{r\in M}(a_r-2)$, we obtain

$$
 A+W+1\le2\Delta,\qquad 2|F|\le1+\sum_{r\in M}a_r-W, \tag{2}
$$

where $W$ counts the members of $M$ that are not equal to the entire divisor sum of any regular member of $F$. Section 6 gives a uniform reciprocal tail controlled by $\Delta$. For example, one shared non-Fermat target of exponent two now allows **no** shared Fermat target. That example does not exclude a single non-Fermat shared target on its own.

The two ingredients are different. An arithmetic separation argument rules out even one equal pair of repunits at distinct Fermat prime bases. This alone eliminates equality in RC22. With one unit to spare we then need the identity of the second supplier, a small residue calculation and an abundancy estimate along at most one exceptional path. This supersedes the open equality case of [CN25](Cancellation-network-2026-12-22-CN25.md). It uses neither its large exponent bound nor a conjectural height inequality. The analytic and Diophantine inputs are listed below. The arguments are ordinary mathematical proofs proposed for review. No formal verification or priority is claimed. The existence question and the square-numerator conjecture remain open.

## 1. A special case of the Goormaghtigh equation

**Lemma 1.** For distinct Fermat primes $f<g$ and even integers $a,b\ge2$,

$$
G_{a+1}(f)\ne G_{b+1}(g).
$$

No primality of the lengths or of the common value is assumed.

**Proof.** Write $f=2^u+1$, $g=2^v+1$. Each exponent is a power of two by the odd-factor identity for $X^j+1$. Thus $k=v/u$ is a power of two at least two. Suppose equality holds. Then $a>b$, but $a<kb$ because $f^k>g$ and the terms with indices divisible by $k$ in $G_{kb+1}(f)$ already exceed $G_{b+1}(g)$ in sum.

Write $d=2^{v_2(a)}$. Subtracting 1 in the common value gives $g\mid f^a-1$. The order of $f$ modulo $g$ divides both $a$ and $2^v$, hence divides $d$. If $d<k$, then $d\le k/2$ and $f^d<2^{2ud}\le2^v<g$, impossible. Also, by lifting the valuation of the common value minus one,

$$
v_2(b)=v_2(a)+v_2(f+1)-1\ge v_2(a)
$$

since $g\equiv1\bmod4$. In particular $k\le d\le b$ and $kb-a$ is a positive multiple of $d$. The exact equation is

$$
2^{v-u} f^{a+1}=g^{b+1}+2^{v-u}-1.
$$

Taking natural logarithms after dividing by $2^{v(b+1)}$ gives

$$
uk\log 2\le u(kb-a)\log 2
 <(a+1)\log(1+2^{-u})<kb\,2^{-u}.
$$

Hence $b>u2^{u-1}$. The essential extra factor $k$ on the left came from using the order and the valuation together.

For the opposite estimate apply the rational version of Matveev's theorem [1] to

$$
0<\Lambda=2^{v-u} f^{a+1}g^{-(b+1)}-1
=(2^{v-u}-1)g^{-(b+1)}<g^{-b}.
$$

The three heights are $\log2,\log f,\log g$. Each coefficient in absolute value is at most $B=ub^2$, since $k\le b$ and $a+1\le kb$. The constant $1.4\cdot30^6\cdot3^{4.5}$ is less than $2\cdot10^{11}$. Dividing by $\log g$ and using $(\log2)\log f<u$ (check $u=1,2$ directly, then $f<2^{u+1}$) yields

$$
b < 2\cdot10^{11}u(1+\log(ub^2)). \tag{3}
$$

For $u\ge64$, $b/(1+\log(ub^2))$ increases from $b=u2^{u-1}$ onward. At that point the parenthesis is below $1+5u$, and $2^{u-1}>2\cdot10^{11}(1+5u)$ already at 64 and thereafter. Thus $u<64$. The candidate $2^{32}+1$ is divisible by 641, leaving $u=1,2,4,8,16$. At $b=10^{16}$ the parenthesis in (3) is below 102 for these $u$. The same monotonicity gives $b<10^{16}$ and $m=a+1\le b^2<10^{32}$.

For $v\le16$ we use Bennett, Garbuz and Marten [2, Theorem 3] for both bases at most $10^5$. Both of their solutions have smaller base 2. At $v=32,64,128$ the respective proper factors $641,274177,59649589127497217$ exclude primality. For $v\ge256$, put $J=vb+u$. Then

$$
 f^m 2^{-J}=(1+2^{-v})^{b+1}+(1-2^{u-v})2^{-J},
\quad
0<m\log_2 f-J<4\cdot10^{16}2^{-256}.
$$

For the upper estimate use $\log(A+t)\le\log A+t$ for $A\ge1,t\ge0$ and $\log 2>1/2$.

The [checker](verify_FR26_20261222.py) and [log](Fermat-returns-2026-12-22-FR26.log) give, for each of the five smaller bases, coprime $P,Q$ with $10^{33}<Q\le10^{40}$ and $|\log_2 f-P/Q|<1/Q^2$. Since $m<Q$, this forces

$$
 |m\log_2 f-J|\ge 1/Q-m/Q^2>1/(2\cdot10^{40}),
$$

a contradiction. These five interval checks use exact fractions. For $1<z\le2$ use $t=(z-1)/(z+1)$ and sum $2t^{2i+1}/(2i+1)$ for $0\le i<130$, adding at most $2t^{261}/(261(1-t^2))$ for the remainder. Apply this to $2$ and $f/(f-1)$, using $\log_2 f=u+\log(f/(f-1))/\log 2$. The approximant search only proposes fractions. The interval endpoints certify them. This completes the proof.

## 2. Charging the exceptions once

Let $q$ be the Euler prime. The single factor of 2 in $\sigma(N)$ gives $q\equiv a_q\equiv1\bmod4$ and the remaining bases are regular, with positive even exponents. For each odd prime $z$,

$$
 e_{xz}=v_z(G_{n_x}(x)),\qquad \sum_{x\in S}e_{xz}=a_z
$$

with $a_z=0$ off $S$. A positive entry is active if the order of $x\bmod z$ is greater than two. None can go to a Fermat prime since $4\nmid n_x$. Let $d_x,i_z$ count active targets and suppliers respectively. Each divisor of $n_x$ greater than two requires a separate active target by the cyclotomic argument in [FC23, §1](Fermat-capacity-2026-12-22-FC23.md). Thus regular $d_x\ge1$, with $n_x$ prime if $d_x=1$. Also $d_q\ge2$ if $a_q>1$.

Write $U=S\setminus(F\cup M)$ for the uniquely supplied primes. Double counting active entries gives exactly

$$
\Delta=D+Q_0+B_0+C,\quad
D=\sum_{x\ne q}(d_x-1),\quad Q_0=d_q,\quad
B_0=\sum_{z\in U}(1-i_z),\quad C=\sum_{r\in M}(a_r-i_r). \tag{4}
$$

All terms are nonnegative. In $C$, an inactive entry costs its full exponent and an active one costs $e_{xr}-1$. A **split** means a regular source with $d_x>1$.

A regular $f\in F$ has no inactive output since $f-1$ is a power of two and $n_f$ is odd. Call $f$ good if $G_{n_f}(f)$ is a prime in $M$. Lemma 1 makes this map injective. Let $h$ count all remaining members of $F$, including $q$ if present. We claim $h\le\Delta$.

* A split costs one from $D$. An Euler member costs one from $Q_0$ since a shared Euler prime has exponent at least five.
* A nonsplit regular Fermat row is a prime power. If its target is in $M$ and the payment exceeds one, use a unit from that entry of $C$.
* At an unshared regular target the payment is a square. The odd-length square classification [3] leaves only $G_5(3)=11^2$. Then 11 is unshared of exponent two, and $G_3(11)=7\cdot19$ splits. Charge that unit of $D$ at 11, outside $F$.
* If the target is the unshared $q$, at most one such row exists. Use one unit of $Q_0$ if $a_q>1$. Otherwise $(q+1)/2$ has a prime factor outside $F$, by the following test. Its inactive Euler payment uses a unit of $B_0$ or a separate inactive unit of $C$.

Here and below we use the test of [FC23, §2](Fermat-capacity-2026-12-22-FC23.md). Put $T(x)=(x^2+x+1)/3$ on integers $x\equiv1\bmod3$. If $(q+1)/2$ is supported on $F$, then **neither $G_L(f)$ nor any iterate under $T$ can be $q$** for Fermat $f$ and odd $L>1$. Indeed for the least factor $g$ of $(q+1)/2$, each prime factor is $1\bmod(g-1)$, so $2(g-1)\mid q-1$. The initial value is $1\bmod3$ and has valuation at 2 after subtracting one equal to $v_2(L-1)+v_2(f+1)-1\le v_2(L-1)+1$. The map $T$ preserves that valuation by $3(T(x)-1)=(x-1)(x+2)$. Thus an equality with $q$ forces $g-1\mid L-1$, giving $G_L(f)\equiv1\bmod g$ (including $g=f$). This persists under $T$, contradicting $q\equiv-1\bmod g$.

The charges use distinct units. In particular the two Euler cases are mutually exclusive. Now $|F|-h=|M|-W$. Substitution into (4) gives $1+A+W=\Delta+h\le2\Delta$, proving (2) and ruling out $\Delta=0$ without any abundance estimate.

## 3. What one unit would require

Assume $\Delta=1$ through §5. Then $a_q=1$ and $q$ is unshared. Every $a_r$ for $r\in M$ is even, so $A\le1$ gives $A=0$. Consequently

$$
|F|=|M|=m,\qquad a_r=2\ (r\in M),\qquad h=W\le1.
$$

We have $m>0$. Otherwise all targets are unshared and the number of odd prime incidences equals $|S|$. Each row has at least one, including $q+1$ since $q\equiv1\bmod4$. So each has just one. At least three primes are needed since $(3/2)(5/4)<2$. Some regular row therefore supplies an unshared regular square, forcing $3^4\to11^2$ and a split at 11, impossible.

Every payment into $M$ is one because it is shared with exponent two. At a nonsplit regular source of prime length $L$ we have exactly

$$
G_L(x)=L^\epsilon z^b,\qquad \epsilon\in\{0,1\},
$$

where $z$ is the active target. An inactive factor occurs precisely when $L\mid x-1$, then with valuation one by lifting. Call such a row normalized. A payment to an unshared regular target is a full even power. The pure exception $3^4\to11^2$ is impossible here too. It would consume the split at 11, with $h=W=1$. Its two outputs 7 and 19 cannot be Euler primes or unshared regular primes, and neither is a good return from a Fermat prime at least 5, whose smallest value is 31. That would give $W\ge2$.

### The first two returns from 3

If 3 is good, set $R=G_L(3)$ and $Z=T(R)$. Then

$$
R\equiv4\bmod9,\qquad Z=(3^{2L-1}+1)/4\equiv7\bmod9.
$$

The integer $Z$ is not a square, since $(2Y-1)(2Y+1)=3^{2L-1}$ forces the smaller factor to be one. Also $Z$ is **never** a good return. For $f>3$ Fermat, its residue modulo 63 is 5 or 17 by the period of $2^u$ for $u=2^j$, $j\ge1$. In either case $f^6\equiv1\bmod63$ and $f-1$ is invertible there. Checking the three odd lengths modulo six gives

$$
G_K(f)\equiv7\bmod9\ \Longrightarrow\ G_K(f)\equiv4\bmod7 .
$$

But $Z$ is $0,1$ or $5\bmod7$. The return from 3 itself is $4\bmod9$. Finally $T(x)$ for $x\equiv1\bmod3$ is $1$ or $7\bmod9$, never $R$. The function $T$ is strictly increasing on positive arguments, so $T(x)=Z$ forces $x=R$. These are restrictions on the **second** supplier even when one slot has already been filled.

### How many paths can contain high exponents?

By an ordinary vertex we mean a regular member of $U$. First suppose there is no split. The one unit in (4) is an inactive payment into $U$ or $M$. Only $q$ can pay an ordinary target inactively, since an inactive regular payment is one. Thus there is at most one ordinary vertex $y_0$ supplied inactively. With a split, there are no such inactive payments outside $F$, and $(q+1)/2$ is supported on $F$.

In the split case we first locate its source $s$.

* If $s\notin F$, all Fermat rows are good by §2 and the exclusion of $3^4\to11^2$. Every member of $M$ is then $1\bmod3$, since every odd-length Fermat return is. All send 3, and $3\in F$ because an unshared regular 3 cannot receive just one inactive copy. If $R$ does not split, $Z$ is a unit in $M$ or $q$ since it is nonsquare. Neither is possible by the preceding tests. Thus $s=R$.
* If $s\in F$, exactly one member of $M$ is missed. If there is any good return, $3\in F$ as above. When 3 is good, $R$ cannot split and $Z$ must be the missed member of $M$. This also gives $L\ge7$. For $L=3$, $R=13$ and $Z=61$ would split since $T(61)=13\cdot97$. Length 5 does not yield a prime $R$.

Thus a split has active part either $G_{n_s}(s)$ at a Fermat prime or $Z$ at $R$. Both are nonsquares by [3] and the preceding argument. The two active targets therefore include at most one ordinary vertex $y_0$. The other targets take units. With or without a split, there is **at most one initial ordinary vertex** of these exceptional types.

Here is the classification of the other ordinary vertices.

1. A nonsplit exponent-two source paying an ordinary vertex $y$ must satisfy $T(x)=y^{a_y}$, by [3]. Then $y\equiv1\bmod3$ by order and $a_y=2$ by Nagell's theorem [4]. Call these Pell recipients. The total of $1/(y-1)$ is below $0.007$ by [CN25, §2](Cancellation-network-2026-12-22-CN25.md). Indeed $(2y)^2-3((2x+1)/3)^2=1$ gives the even first coordinates of the positive Pell solutions, with half-coordinates $1,13,181,\ldots$ of successive ratio at least 13. The value 13 requires even $x=22$.
2. Every other nonsplit payment to an ordinary vertex has form $G_f(x)=f y^{a_y}$ for $f\in F$, $f\ge17$. Indeed the payment has to be normalized by [3]. If the inactive factor were outside $F$, it would consume the sole slack unit, leaving no split and no $y_0$ (a single copy cannot fill an ordinary target). The backward argument below then excludes any ordinary high exponent, so this row of length above 3 cannot occur. Label 5 is impossible by the descent in [CN25, appendix](Cancellation-network-2026-12-22-CN25.md). Order gives $y\equiv1\bmod 2f$, hence $y\ge103$ (35 and 69 are composite).

To see the path assertion without assuming the labels in advance, trace any ordinary exponent greater than two backwards. A nonsplit supplier cannot be an exponent-two row by step 1, or a Fermat row by [3]. All shared non-Fermat primes have exponent two. The predecessor must therefore be another ordinary high exponent unless we have reached $y_0$. A cycle entirely of ordinary vertices is impossible. Their full product $P$ of components would divide $\sigma(P)$ despite $1<\sigma(P)/P<2$ by multiplicativity and the missing Euler component. This proves the assertion even if an inactive payment elsewhere has consumed the slack. In particular the vertices of step 2 form one path after $y_0$, allowing a final recipient of exponent two. A Pell recipient can only lead to another Pell recipient or an endpoint, since the split, if present, is in $F\cup M$.

Here and later we use a dyadic index $t_x=v_2(x-1)+v_2(a_x)$. At a normalized source of odd prime length $f$ we have $2^{t_x}\le(x-1)(f-1)/f<x$. On passage to a full ordinary component,

$$
t_y\le v_2(y^{a_y}-1)=t_x-1 .
$$

Indeed in $G_f(1+w)-f$ the linear term has valuation $v_2(w)+v_2(f-1)-1$ and higher terms have strictly larger valuation by $v_2(j(j+1))\le j-1$ at degree $j\ge2$. The inequality follows by lifting at $y$. See [SC24, §3](Strict-capacity-2026-12-22-SC24.md).

Each step-2 recipient except possibly the last is a normalized source of length at least 17, so $t_y\ge5$. These indices are distinct. The indices 5 and 6 and one final recipient each cost at most $1/102$. For $t_y\ge7$ the cost is at most $2^{-t_y}$. Thus the sum of $1/(y-1)$ over **all ordinary vertices except $y_0$** is less than

$$
0.007+3/102+1/64<0.053. \tag{5}
$$

### Why 5, when present in F, must be paid by q

There must be a regular supplier as 5 is shared. A split at a Fermat prime or $R$ cannot send 5, and no nonsplit Fermat source can. Every such regular supplier is ordinary of length 5 with $x\equiv1\bmod5$. It terminates the high path by the label-5 descent, sending the unit $G_5(x)/5$ to $M$ or $q$. There is at most one such supplier. Hence $5\mid q+1$. Also $G_5(x)/5\equiv1\bmod5$ by expansion at 1, so its target is in $M$ since $q\equiv4\bmod5$.

## 4. The case with no split

If $h=0$, all $M$ are good images and supply 3, hence $3\in F$. Here we use that a nonsplit regular row only supplies one inactive copy, insufficient for an unshared 3. Since $Z$ is nonsquare and not good, it must be $q$. If $h=1$, a Fermat row must pay $q=G_K(f)$ directly, by the list of exceptions in §2. In both cases $q\equiv1\bmod3$ and the test in §2 forces $(q+1)/2$ to have a factor outside $F$. This consumes the only slack unit as an inactive Euler payment.

If $q=G_K(3)$ then $(q+1)/2=(3^K+1)/4$ has no odd Fermat divisor. Such a divisor would force the order of 3 to divide both $2K$ and a power of two, hence to be 2, which would make it divide 4. The half cannot be a square by the coprime factors argument of §3. Thus $q$ pays just one member of $M$ and there is no $y_0$. All ordinary vertices are Pell recipients. No regular source can pay any Fermat prime other than 3, so $F=\{3\}$ and $m=1$. Since $q\ge13$ and $M$ has base at least 7, the abundancy upper bound is at most $(3/2)(7/6)(13/12)/(1-0.007)<2$.

In the other cases $q\equiv1\bmod5$. For $q=Z$ use $R\equiv1,3\bmod5$ and $T(1),T(3)\equiv1\bmod5$ in modular arithmetic. For $q=G_K(f)$, $f>3$, use $K\equiv1\bmod4$ from $q\equiv1\bmod4$ and $f\equiv1\bmod4$. Here $f=5$ or $f\equiv2\bmod5$. Thus 5 cannot be shared by §3, nor can it be unshared since its only possible full inactive supplier is $q$.

If $3\notin F$, no good image is possible since it would supply 3. Hence $m=1$, $3\notin S$ as $q\equiv1\bmod3$, and we use the first bound below. Otherwise 3 is good. If $q=Z$ and $L=3$, then $(q+1)/2=31$ pays a merger, so there is no $y_0$. There cannot be a regular supplier of any Fermat prime except 3. This forces $F=\{3\}$ and $M=\{13\}$, excluding 31. If $q=G_K(f)$ with $f\ne3$, then $Z$ is the missed member of $M$, so $L=3$ would split at 61. Thus $L\ge7$ and $R\ge1093$ in all remaining cases. Also $q\ge1093$ since either $q=Z>R$ or $f\ge17$ and $K\ge5$.

We record the numerical comparisons explicitly. For a subset with $\sum 1/(p-1)<c<1$ the product of $p/(p-1)$ is less than $1/(1-c)$ by the product inequality or the logarithm. For the Fermat factors the full product is at most 2 by $\prod_{j=0}^b (1+2^{-2^j})=2(1-2^{-2^{b+1}})$. Omitting 3 or 5 gives respectively $4/3$ or $8/5$. The good images from $f\ge17$ together cost less than $0.004$ in reciprocal sum since they are at least $f^2+f+1$ and $1/306+4/(3\cdot257^2)<0.004$. When present, $R\ge1093$ and $Z>R$ each cost below $0.001$.

* With no 3, the unique merger and possible $y_0$ are distinct primes at least 7, so their factors together are at most $(7/6)(11/10)$. With $q\ge13$ and (5) the upper bound is $(4/3)(7/6)(11/10)(13/12)/(1-0.053)<2$.
* With 3 good and $L\ge7$, use (5), the good images, $R$, possibly $Z$ and $q$. Apart from $F$ and $y_0$ this costs at most $0.053+0.004+3(0.001)=0.060$. The upper bound is $(8/5)(7/6)/(1-0.060)<2$.

Both contradict $2=\sigma(N)/N<\prod_{p\in S}p/(p-1)$.

## 5. The one split

All inactive payments now go to $F$. Every Fermat prime present belongs to $F$, $(q+1)/2$ is supported on $F$, and $q$ is an active target, hence not Fermat and at least 13.

Trace each active output from $s$ or any other member of $M$ through ordinary vertices up to the next $M$ or $q$. These paths end by the no-cycle argument in §3. An output from a nonsplitting merger $r\equiv1\bmod3$ follows $T$: it gives the terminal prime itself or an ordinary square, in which case we proceed from its positive square root, a Pell recipient $1\bmod3$ of exponent two. In particular the last row on such a path pays exactly $T(x)$.

**The Euler endpoint modulo 5.** Suppose $5\in F$, so $q\equiv4\bmod5$ and one path from the split passes through the ordinary length-5 source of §3, ending at a member of $M$ congruent to $1\bmod5$. There is only one ordinary start from the split, so this is the only such path with ordinary interior from $s$. Its first ordinary exponent is divisible by four. In fact the length-5 source and every predecessor back to $y_0$ on this ordinary path have length 5 or a Fermat prime at least 17.

If $q$ is reached from a nonsplitting merger $r$, then $r\equiv1\bmod3$. Otherwise $G_3(r)$ is pure, cannot be an ordinary square by [3], and takes residues $1,2,3\bmod5$, excluding $q$. For $r\equiv1\bmod3$ use the following transition table.

| $x\bmod5$ | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| $T(x)\bmod5$ | 2 | 1 | 4 | 1 | 2 |

The last base giving $q$ must be $2\bmod5$. If it came from an ordinary square step, its predecessor had to give $4\bmod5$ and was itself $2\bmod5$. Repeating proves $r\equiv2\bmod5$. This $r$ cannot be a good image. Indeed only a base $f>5$ with length $K\equiv3\bmod4$ gives that residue among good images (the base 3 yields 1 or 3). Then $r\equiv3\bmod4$ and $T(r)\equiv3\bmod4$ by $3(T(r)-1)=(r-1)(r+2)$. No ordinary square or Euler endpoint is possible in the first step. **Consequently the merger leading to $q$ must be a missed merger congruent to $2\bmod5$ and $1\bmod3$.**

We separate the possibilities for the split.

### 5.1. Split at R

All mergers are good, and $L\ge7$ because $T(13)=61$ is prime. The second input to $R$ cannot come along any other merger path, since $T(x)$ avoids $4\bmod9$. Thus it comes from the split at $R$ itself via $y_0$ (there is no self-payment). In particular $y_0\equiv1\bmod3$ by order. It cannot be 7. Indeed $7\mid T(R)$ would imply $R\not\equiv1\bmod7$. An exponent-two row at 7 would lead only through $T$ and could not end at $R$. For exponent above two the prime length cannot divide 6. Thus the row at 7 is pure, cannot give an ordinary square, and must pay $R$ directly, forcing $R\equiv1\bmod7$. Hence $y_0\ge13$.

If 5 is shared, the other output of $R$ takes one unit at $z$, with $Z=y_0^{a_{y_0}}z$. Since $Z\equiv1\bmod5$ and $4\mid a_{y_0}$, $z\equiv1\bmod5$. It cannot be $q$. There is no missed merger that could lead to $q$, a contradiction.

Without 5, $q\equiv1\bmod3$ by order from the split or by a merger path. Thus $(q+1)/2$ uses Fermat primes at least 17 and $q\ge33$. With $y_0\ge11$ the bound is at most

$$
 (8/5)(11/10)(33/32)/(1-0.060)<2,
$$

using (5), the good images and $R$.

### 5.2. Split at a Fermat prime other than 3

Here $y_0$ if present is at least 11. It is not Fermat, and the possible residues of $s$ modulo 7 are 3 and 5, both of order six, impossible for an odd length. If 3 is absent there are no good images. Use the first comparison in §4 with the missed merger, $y_0$ and $q$. Otherwise 3 is good, all mergers are $1\bmod3$, and $Z$ is the missed merger with $L\ge7$.

The second input to $R$ cannot come from a merger path by the test modulo 9. The second input to $Z$ cannot come from a merger path either, since $T(x)=Z$ forces $x=R$ and that input is already used. The two outputs of $s$ are therefore committed to those two endpoints. In particular $q$ comes from a merger path. If 5 is shared, the only missed merger is $Z\equiv1\bmod5$, contrary to the required residue 2. Without 5, $q\equiv1\bmod3$ gives $q\ge33$ as before. The bound from §5.1 still holds including $Z$, since $0.053+0.004+0.002<0.060$.

### 5.3. Split at 3

Write $w$ for the sole missed merger. Again $y_0\ge11$ if present since the order of 3 modulo 7 is six. First suppose 5 is absent. Then $q\ge33$ since $(q+1)/2$ is supported on 3 and Fermat primes at least 17. In the pure power of 3 case $q=2\cdot3^j-1\equiv1\bmod4$ requires odd $j$ and $q=5$ is excluded. The merger $w$ has an input from outside 3. The source $x$ is a nonsplit regular prime outside $F$ since $w$ is missed. It is at least 11. Indeed $x$ is either a good image, $y_0$, or one of the two classes in §3 (it cannot be $w$ itself). Thus $w>x^2/3$ by its unit payment: a normalized length above 3 is smaller than $x$, and a pure row gives an even larger value. So $w\ge41$. The bound is at most

$$
 (8/5)(11/10)(41/40)(33/32)/(1-0.057)<2.
$$

Finally suppose $5\in F$. One path of the split ends in $M$ via length 5, as above. Its initial power $y_0^{a_{y_0}}$ is $1\bmod5$. The other output is a unit $z$ congruent to $G_{n_3}(3)\equiv1$ or $3\bmod5$. Neither endpoint is $q$. Hence $q$ must come from a merger path, forcing $w\equiv2\bmod5$ and $w\equiv1\bmod3$. Neither split path can end at $w$ either. No good Fermat row pays $w$. Now every merger is $1\bmod3$. **Both** inputs to $w$ must therefore be $T(x)$ from two distinct final bases. Strict increase of $T$ forbids this. This is the point where checking each incoming slot separately loses the contradiction.

This exhausts (4) with one unit and proves (1).

## 6. Arbitrary slack, branching and the remaining problem

Return to arbitrary $\Delta$. The following estimate for integer $X\ge3$ bounds the large prime contribution in terms of the same slack:

$$
\sum_{\substack{p\in S\\p-1\ge X}}\log\frac p{p-1}
\ \le\ \frac{(3\Delta+2)(2\log_2 X+6)+2\Delta+2}{X}. \tag{6}
$$

**Proof.** Separate $F$, good images, the other $W$ mergers, $q$ if needed, and ordinary vertices. Put aside all ordinary Pell recipients from nonsplit exponent-two sources. Their reciprocal tail is at most $2/X$ by §3. The others can be arranged on at most $3\Delta$ paths as follows.

Start a path at each remaining ordinary target supplied inactively, from a split, actively from $q$, from a nonsplit regular merger of exponent at least four, or by the one pure-square exception $3^4\to11^2$. The number of starts is at most

$$
B_0+2D+Q_0+\lfloor A/2\rfloor+1\le3\Delta
$$

by (2) and (4). Every other such ordinary target has a unique nonsplit ordinary predecessor via a normalized row. A Pell predecessor with exponent two would give another Pell recipient or would split. This proves coverage by tracing backwards, since unshared cycles are impossible. No label restriction to Fermat primes is needed in this paragraph.

Along each path all nonfinal $t_x$ are distinct and below $\log_2 x$. Thus at most $1+\log_2 Y$ members have base at most $Y$, including a possible final base. Each of $F$ and the good images has the same count bound since there are at most $1+\log_2 Y$ possible Fermat bases up to $Y$ and images exceed their bases. Sum $1/(p-1)$ over $2^jX\le p-1<2^{j+1}X$ using $Y=2^{j+1}X$. The total per class or path is at most $(2\log_2 X+6)/X$. Add $(W+1)/X\le2\Delta/X$ for the missed mergers and Euler prime. This proves (6). It removes dependence on the number and sizes of participating primes **at fixed slack**. We have no absolute upper bound on $\Delta$.

### A common operator and a smaller feedback problem

Use the exact active graph, suppressing unshared regular nonsplitting vertices with an active input. Each suppressed vertex has one active predecessor and one active successor. A suppressed cycle would be an unshared cycle. Keep $F,M,q$, ordinary splits and ordinary vertices with no active input. A path ending at a merger represents one actual active incidence there, even if two different paths have the same start. Multiply neither valuations nor path counts along an edge. The final valuation surplus has already been charged in $C$.

On this finite retained set let $B_{ru}$ count paths from $u$ to $r$ divided by $a_r$ for $r\in M$, and put the other rows zero. Delete the columns of splits and of $q$ if active, yielding $B_0'$ with row norm at most one in $\ell^\infty$ and column norm at most $1/2$ in $\ell^1$. Thus $\|B_0'\|_2\le1/\sqrt2$, even with cycles. At most $2D+Q_0$ paths are lost, so the merger residual sum on the constant signal is at most $(C+2D+Q_0)/2$. A split with two outputs may alone attain column mass one before deletion. Unqualified iteration of the full operator need not contract.

Write $B=B_0'+UV^\top$ with $V$ selecting the removed columns and $U$ their original values. There are at most $D+\mathbf1_{Q_0>0}\le\Delta$ columns. Put $H=(I-B_0')^{-1}$. Then $\|H\|_2\le(1-1/\sqrt2)^{-1}$. Solving $(I-B)x=b$ reduces exactly to

$$
(I-V^\top H U)y=V^\top H b,\qquad x=H(b+Uy),\qquad y=V^\top x .
$$

Thus feedback across arbitrarily many nonsplitting mergers is concentrated in at most $\Delta$ variables. Equivalently, on $\ker V^\top$ the residual norm is at least $(1-1/\sqrt2)\|x\|_2$. This bounds the number of small singular directions, without asserting a bound on their conditioning. The matrix is a consequence of integer feasibility. Real solutions are not sufficient to reconstruct prime data.

The transfer from [Joint](../../recursive-atg/Joint.pdf), [Lifts](../../recursive-atg/Lifts.pdf) and [Learning Note 2, §§5–12](https://github.com/jacobalansussman/mathslop/blob/3513765b5487fe0df1447abea2e2ce18efb1ca82/papers/geometry-of-learning/Proof-access.pdf) is the decision to preserve a common predecessor and test which continuations a summary can lose. The backward residue test at 5 follows **every possible** ordinary continuation to the Euler endpoint. A summary retaining only the separate admissible input sets would accept two requests with the same unique predecessor. The final test restores its identity. In (4) one also needs the actual valuations. For example $G_3(313)$ and $G_5(59)$ use two and one copies of 181. They separately fit a budget of two and jointly fail. This is a local example only.

The path representation is linear in the supplied active graph size. Applying $B_0'$ once costs one addition per retained path and one division per merger. Explicitly forming $H$ can require quadratic storage and the smaller matrix can be dense. The inverse can instead be applied by a convergent series for estimates. Exact rational costs, prime discovery, and the number of possible graphs have no uniform bound here. Neither the learning analogy nor a failed search proves infeasibility.

**Next proof obligation.** With $\Delta=2$, (2) permits one exponent-four merger when $q$ is unshared. It also permits two split sources. At that point a normalized length-5 payment need no longer identify a unique path. The immediate question is whether the two prospective final suppliers can be tracked together through both exceptional paths, including a merger of exponent four, without relaxing a payment of two into two independent choices. A general proof would also have to deal with unbounded slack.

## Sources and reproduction

1. E. M. Matveev's lower bound in the rational formulation of A. Languasco, F. Luca, P. Moree and A. Togbé, [Sequences of integers generated by two fixed primes](https://doi.org/10.1007/s12188-025-00293-9), Theorem 2.1.
2. M. A. Bennett, B. Garbuz and A. Marten, [Goormaghtigh's equation: small parameters](https://personal.math.ubc.ca/~bennett/BeGaMa-PMD-2020.pdf), Theorem 3. This published finite-range theorem is imported. Its computation was not rerun.
3. Y. Bugeaud and P. Mihăilescu, [On the Nagell–Ljunggren equation](https://journals.msp.org/mscand/article/download/659/658), Theorem NL(i), the square case.
4. T. Nagell, as recalled in [V. Patel, Theorem 4.1.1](https://wrap.warwick.ac.uk/id/eprint/95153/1/WRAP_Theses_Patel_2017.pdf), on $x^2+x+1=3y^n$ for $x,y>1$, $n>2$.
5. The [CN25 appendix](Cancellation-network-2026-12-22-CN25.md) excludes $G_5(x)=5Y^2$ for $x>1$ by descent. That project proof is an input to §3 and should be reviewed together with this note. The site directory also contains the [CN25 checker](verify_CN25_20261222.py).

Run `python3 -B verify_FR26_20261222.py` with Python 3.10 or later, standard library, assertions enabled, and compare stdout with the [log](Fermat-returns-2026-12-22-FR26.log). The checker verifies the rational approximants and constants, residue tables, sample valuation laws, finite budget tests and abstract matrix examples. These checks do not certify the logical case split, the imported results, or nonexistence. Previous drafts and their scopes are preserved.
