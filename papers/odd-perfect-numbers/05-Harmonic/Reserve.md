# Counting prime factors outside the prime values of the third cyclotomic polynomial

**Jacob Sussman** · AI-assisted proof draft for review

For an integer $N>1$, write $\omega(N)$ for its number of distinct prime factors and $\Omega(N)=\sum_{p\mid N}v_p(N)$, counting multiplicity.

**Theorem.** For every odd perfect number $N$, with $\delta=1$ if $3\mid N$ and 0 otherwise,
$$
                \boxed{29\Omega(N)\ \ge\ 78\omega(N)-69-78\delta.}        \tag{1}
$$
Our main results, proved in Sections 5 and 6, are the following additional unconditional bounds.
$$
 \boxed{42\Omega\ge113\omega-218,\qquad
        127\Omega\ge342\omega-339\ \text{ if }3\nmid N.}
$$
We retain (1) because one should use the maximum of the applicable bounds. The second stage brings in $\Phi_5$ at fourth powers and a residue calculation in $\mathbb F_{25}$.

[Clayton and Hansen, Integers 23 (2023), A79](https://math.colgate.edu/~integers/x79/x79.pdf) gave slopes $99/37$ in general and $51/19$ when $3\nmid N$. [Pierre Gourseaud's Lean project](https://github.com/p-gourseaud/odd_perfect_bigomega_linear_bounds/tree/d7ea72b90fe61045216cbe89da44c2b9995e998c) reports the bounds $(51\omega-96)/19$ and $(78\omega-69)/29$, respectively. For $3\mid N$, (1) exceeds the former by $3(\omega-3)/551$. The latter is exactly the $3\nmid N$ case of (1). The general slope $113/42$ exceeds $51/19$ by $5/798$. For $3\nmid N$ the improvement in slope is $12/3683$, with the stronger line overtaking (1) only at $\omega>89$. We make no claim of priority.

The proof counts the largest primes dividing $p^2+p+1$ as in the linking method of Clayton and Hansen. We keep a record of collisions. A shared largest prime can force another prime which is absent from the list. In Sections 2–4, counting these primes and weighting the remaining copies by the type of their supplier gives (1).

## 1. The rows and their targets

Let $E$ be the unique prime in $N$ of odd exponent $e_0$, which exists since $v_2(\sigma(N))=1$. Necessarily $E\ne3$ since $1+3+\cdots+3^{e_0}$ would be divisible by 4. Excluding $E$ and 3, let $S$ consist of the primes of exponent two and $T$ those of exponent at least four. Put
$$
 s=|S|,\qquad t=|T|,\qquad h=v_3(N),\qquad
 v=e_0+\sum_{q\in T} v_q(N),\qquad \delta={\bf1}_{3\mid N}.
$$
Then
$$
      \omega=s+t+1+\delta,\qquad \Omega=2s+h+v,\qquad v\ge4t+1 .
$$

Put $F(X)=X^2+X+1$. For $p\in S$ call $F(p)$ its row. A target is a prime dividing the row. Because $\prod_{p\mid N}\sigma(p^{v_p(N)})=2N$, each odd prime $q$ receives at most $v_q(N)$ copies from all rows of $S$ combined. A target other than 3 is $1\bmod6$, by the order of $p$ modulo that target. Also $v_3(F(p))=1$ if $p\equiv1\bmod3$ and zero otherwise.

Use the following letters for **counts** and write $A,B,C,D$ for the classes counted by $a,b,c,d$, respectively.

| $p\bmod 3$ | $\Omega(F(p))=1$ | $2$ | $3$ | $\ge4$ |
|---|---|---|---|---|
| $1$ | impossible | $b$ | $d$ | $f$ |
| $2$ | $a$ | $c$ | $e$ | $g$ |

Write
$$
     P=b+d+f,\qquad
     \mathcal U=\{F(p):p\text{ in class }A\}.
$$
Then $|\mathcal U|=a$ by strict increase. There are $P$ possible targets in $S$, all of them $1\bmod3$, and at most $t+1$ other targets besides 3. Counting contributions to 3 and then to all other primes gives
$$
 \begin{aligned}
                    h&\ge P,\\
               2P+v&\ge a+b+2c+2d+3e+3f+4g.
 \end{aligned}                                                       \tag{2}
$$

## 2. Shared largest primes

Link each row of $A,B,C,D$ to its largest prime $L$. There are two forms
$$
 \begin{array}{lll}
   F(x)=qL, & x\equiv5\bmod6, & q=1\ (A)\ \text{or a prime}\le L\ (C),\\
   F(y)=3rL, & y\equiv1\bmod6, & r=1\ (B)\ \text{or a prime}\le L\ (D).
 \end{array}
$$
Here $L\ge7$, $x<L$ and $y<\sqrt3 L$. The second form allows $r=L$, as in $F(313)=3\cdot181^2$.

For a given $L$ two distinct inputs cannot occupy the same root of $F$ modulo $L$. Their nonzero difference would be $\pm L$, impossible by parity. Thus at most two rows link to $L$ and two such inputs sum to $-1$ modulo $L$. Since $L\equiv1\bmod6$, their sum plus one must be

* $5\bmod6$ for two inputs of the first form, impossible as it is less than $2L$,
* $3L$ for two inputs of the second form, since it is $3\bmod6$ and less than $4L$,
* $L$ for a mixed pair, since it is $1\bmod6$ and less than $4L$.

No $B$ input can occur in a pair of the second kind, since $\sqrt{3L}+\sqrt3 L+1<3L$ for $L\ge7$. An $A$ input cannot occur in a mixed pair since then $y=L-1-x=x^2$. Hence the link sets $\mathcal U$ of $A$ and $\mathcal V$ of $B$ are disjoint, of sizes $a,b$ respectively.

Let $I,J,K$ count shared links of types $(C,B),(C,D),(D,D)$, respectively. Put $M=P+t+1$. There are $a+b+c+d-I-J-K$ distinct links and $d-J-2K$ unpaired $D$ inputs.

### Mixed pairs force extra targets

For a mixed pair $x+y+1=L$. Subtraction gives $x-y=q-3r$. Set
$$
     z=x-q=y-3r,\qquad H=\max(q,r).
$$
Here $q$ is prime. We have $x>q$ since $F(x)\ge q^2$ and $q\nmid F(q)$. Expanding gives
$$
       F(z)=3qr,\qquad z\equiv4\bmod6,\qquad 0<z<\sqrt3 H.             \tag{3}
$$
The prime $H$ is a target **absent from all links**. To see this compare $z$ with a putative linked input $p$ at $H$. Either $z-p$ or $z+p+1$ must be a multiple of $H$.

* For $p\equiv5\bmod6$, $z-p$ is $5\bmod6$ in $(-H,2H)$, and $z+p+1$ is $4\bmod6$ in $(0,4H)$.
* For $p\equiv1\bmod6$, $z-p$ is $3\bmod6$ in $(-2H,2H)$, and $z+p+1$ is $0\bmod6$ in $(0,6H)$.

All four alternatives are impossible since $H\equiv1\bmod6$.

For fixed $H$ at most two $z$ are possible, since the difference of two using the same root would be a multiple of $6H$. Each $z$ determines $\{q,r\}$ by (3), hence at most two ordered pairs and thus at most two collisions. If $r=1$, the order is forced and $z<\sqrt{3H}$. A second $z'$ would have to satisfy $z+z'+1=3H$ by the residues and size, impossible since $\sqrt{3H}+\sqrt3 H+1<3H$. We have therefore found at least $I+J/4$ extra distinct primes.

Adding these to the link count gives
$$
       M\ge a+b+c+d-K-3J/4,
       \qquad
       L_*:=2M-2a-2b-2c-d+J/2\ge d-J-2K\ge0.                       \tag{4}
$$

### Two inputs from $D$

Suppose $F(y)=3rL$, $F(y')=3r'L$ and $y+y'+1=3L$. Subtraction now gives $y-r=y'-r'=z$. This integer is positive since $F(y)\ge3r^2$ and $r\ge7$. We have
$$
       F(z)=rr',\qquad z\equiv0\bmod6,\qquad z<H=\max(r,r').
$$
In particular $H\notin\mathcal U\cup\mathcal V$. An $A$ or $B$ input $p$ linked to $H$ would be below $H$. Thus $z=p$ or $z+p+1=H$, both impossible modulo 6. This argument also works when $H=L$.

## 3. A weighted count of the copies

Give a target in $\mathcal U$ weight zero, one in $\mathcal V$ weight one, and every other target except 3 weight two. Ignore 3. Each $B$ contributes one. Each $C$ contributes at least two. Indeed if its largest target lies in $\mathcal V$, (3) with $r=1$ implies that its other target is absent from all links. Each $D$ contributes at least two from its largest target. Each shared pair of type $(C,D)$ or $(D,D)$ contributes at least **six** together. Both occurrences of the largest prime have weight two, and Section 2 finds another copy of weight two, allowing repetitions.

An input $p$ counted by $e$ also contributes at least two. Three factors from $\mathcal U$ are impossible by [Hansen and Nielsen, Integers 22 (2022), A71, Proposition 4.3](https://math.colgate.edu/~integers/w71/w71.pdf#page=7). That proposition rules out $F(p)=F(i)F(j)F(k)$ when all seven numbers $p,i,j,k,F(i),F(j),F(k)$ are prime, without needing distinct factors.

It remains to exclude two factors from $\mathcal U$ and one from $\mathcal V$. Here is the angle argument we will also use later.
Use the Eisenstein integers $\mathbb Z[\zeta]$, where $\zeta=(1+i\sqrt3)/2$. We recall the facts used here, also discussed by Hansen and Nielsen in Section 2. The norm $\mathcal N(a+b\zeta)=a^2+ab+b^2$ is Euclidean since rounding both real coordinates in the basis $1,\zeta$ gives squared error at most $3/4$. Thus we have unique factorization. The units are the sixth roots of unity. The prime above 3 has representative $1+\zeta$ of angle $\pi/6$.

For $q\equiv1\bmod6$ prime, let $\theta(q)\in[0,\pi/6]$ be the angle of a norm-$q$ element, reduced by units and conjugation. Such a prime splits since $X^2-X+1$ has two distinct roots modulo $q$, and the two prime factors are conjugate up to units. The reduced angle is therefore well defined. Since $F(p)$ is the norm of $p+\zeta$, the angle
$$
             \lambda(p)=\arctan\frac{\sqrt3}{2p+1}
$$
is, modulo $\pi/3$, a sum of signed $\theta(q)$ over the non-3 prime factors of the row with multiplicity, plus $\pi/6$ if 3 occurs.

Suppose $F(p)=F(i)F(j)F(k)/3$ with $i,j$ of type $A$ and $k$ of type $B$. Then $i,j\ge5$, $k\ge7$, and $p\ge81$ since $F(p)\ge31^2\cdot7$. The angles of the three primes are $\lambda(i),\lambda(j),\pi/6-\lambda(k)$. Thus $\pi/6$ is a signed sum of $\lambda(i),\lambda(j),\lambda(k),\lambda(p)$ modulo $\pi/3$, impossible as their sum is at most
$$
          2\sqrt3/11+\sqrt3/15+\sqrt3/163<\pi/6 .
$$

For completeness the case of Hansen–Nielsen used here also follows from these angles. If $F(p)=F(i)F(j)F(k)$ with all three factors from $\mathcal U$, unique factorization expresses $p+\zeta$ up to a unit as a product of $i+\zeta,j+\zeta,k+\zeta$ with some conjugated. The unit is 1 since the four angles total at most $4\sqrt3/11<\pi/3$. Modulo 2 all four elements without conjugation have order three and coincide, so exactly one factor on the right is conjugated. Calling that index $k$, comparison of the coefficient of $\zeta$ gives $k(i+j+1)-ij+1=1$. Hence the prime $k$ divides $ij$ while $0<k<\min(i,j)$, a contradiction.

Write $m(U)=\sum_{q\in U} v_q(N)$. We have
$$
    Z:=2m(\mathcal U)+m(\mathcal V)-8a-4b+4P+6\ge0 .                   \tag{5}
$$
Indeed relative to exponent four, each of the $P$ eligible primes from $S$ can lose at most four units in this weighted sum, and $E$ at most six. The total weight available is at most $2(2P+v)-2m(\mathcal U)-m(\mathcal V)$. From the lower bound $b+2c+2d+2e+2J+2K$ just proved,
$$
     W:=2v+3b+6d+8f+6-8a-2c-2e\ge Z+2J+2K .                        \tag{6}
$$

## 4. Certificate

Put
$$
 \begin{aligned}
 D_0&=v-4t-1,\quad H_0=h-P,\quad O=v+b-a-2c-3e-f-4g,\\
 \Delta&=29\Omega-78(s+t)-9.
 \end{aligned}
$$
The first three quantities are nonnegative by Section 1. Direct expansion gives
$$
 \Delta=21D_0+29H_0+6O+3L_*+W+f+4g-3J/2 .                           \tag{7}
$$
Using (4) and (6),
$$
 \boxed{\Delta\ge 21D_0+29H_0+6O+Z+d/2+f+4g.}                       \tag{8}
$$
Indeed $3(d-J-2K)+J/2+2K\ge d/2$. This proves (1). If $e_0\ge5$ we even have $D_0\ge4$ and $Z\ge6$, gaining 90 on the right of (1).

The coefficient in (1) is sharp for the preceding system of counts alone. Drop the additive constants and take
$$
 (a,b,c,d,e,f,g,t,v,h)=(7,0,3,0,9,0,0,10,40,0),\qquad I=J=K=0.
$$
Then $s+t=29$, $2s+h+v=78$, and each term in (7) has zero homogeneous part. These counts supply no primes or solutions to the divisor-sum equations.

## 5. A second count using fourth powers

We now prove, with $m=s+t=\omega-1-\delta$,
$$
 \boxed{42\Omega\ge113m+8,\qquad
         127\Omega\ge342m+3\ \text{ if }3\nmid N.}                 \tag{9}
$$
The key is that squared inputs and fourth-power inputs have to account for copies of the **same primes**. We distinguish primes by residue modulo 5. The prime 5 itself is allowed throughout.

### 5.1. How much of the count is available for exceptions?

Put
$$
  L_0=M-a-b-c,\qquad T_0=J+K,\qquad Y=W-Z-2T_0 .
$$
Here $L_0\ge0$ since (4) gives $L_0\ge d-J-2K+K+J/4$. There are $L_0+I$ places in $M$ outside the links of $A,B,C$. By (6), $Y\ge0$. More explicitly, from the weight available at the $P$ eligible $S$ primes and all of $T,\{E\}$, subtract the following amounts.

* Subtract one per $B$ and two per input counted by $c,d,e$.
* For each of the $T_0$ pairs, subtract two more for one occurrence of the auxiliary prime $H$ found in Section 2.

The remainder is $Y$. In each pair the two basic weights of two are paid by the two occurrences of the shared link. All unused capacity, including weight consumed by other sources, and all excesses beyond these charges contribute nonnegative amounts to $Y$. In particular $I\le Y$ since each $C,B$ collision has a $C$ row of weight three.

One refinement to (4) matters. Write $j$ for the number of the $J$ mixed pairs for which the **smaller** of $q,r$ in (3) belongs to $\mathcal U$. For such a pair put $u=\min(q,r)=F(i)$. As $i\equiv5\bmod6$, the two roots modulo $u$ are $i,i^2$ of residues 5 and 1. Thus $z\equiv4\bmod6$ requires $z\ge3u$. From $F(z)=3uH$ we get $z<H$. A second $z'$ for this $H$ is impossible since $z+z'+1$ would be $3H$ and $z'<\sqrt3H$. These pairs have at most two preimages per $H$, and any other ordering still has its smaller prime in $\mathcal U$. All $J-j$ remaining pairs pay at least one additional unit to $Y$ from the smaller prime, even if $q=r$. Consequently
$$
 L_0\ge u_0+K+(J+j)/4,\qquad Y\ge J-j,\qquad u_0=d-J-2K\ge0 .        \tag{10}
$$

Write $S_+=\{p\in S:p\equiv1\bmod3\}$ and $S_-=S\setminus S_+$. Formula (5) assigns a nonnegative contribution to $Z$ at each prime. Every member of $S_+$ outside $\mathcal U$ contributes at least two, and at least four if also outside $\mathcal V$. The contribution at $E$ is $6$ plus its coefficient in $2m(\mathcal U)+m(\mathcal V)$ times $e_0-4$. This also gives $m(\mathcal V)\ge4b-Z$. Among primes other than 3 dividing $N$, the sum of the excesses of exponents above four is at most $D_0$.

Call a target regular if it belongs to $T$, has exponent four and is not $1\bmod5$. At most $D_0/2$ members of $T$ have exponent above four. Among those of exponent four at most $2+O$ are $1\bmod5$, since each sends a copy of 5 through $\Phi_5(t)=1+t+t^2+t^3+t^4$. Indeed $O$ bounds the total number of copies at $S_+,T,\{E\}$ left after accounting for the squared rows, by (2). No squared row can send 5. Thus if 5 belongs to $T$ or equals $E$ its exponent is at most $O$, and in $S$ it has exponent two.

### 5.2. Bounding the number of $B$ inputs

Let $Z_x=x+\zeta$, and use superscript signs $+,-$ for identity and complex conjugation. Suppose
$$
       F(w)=F(i)F(k)F(a')/9
$$
with $i,k$ of type $B$, $a'$ of type $A$, and $w$ counted by $e$. We claim $i,k$ cannot both be $2\bmod5$. By unique factorization, $3Z_w$ is a unit times the product of the three signed elements $Z_i,Z_k,Z_{a'}$. Indeed each $B$ element supplies one ramified prime and one split factor. The two ramified primes together give 3 up to a unit. Repeated split primes cause no difficulty since $Z_w$ cannot be divisible by both conjugates, which would imply a rational prime divides both its coordinates.

The unit is 1 since even five angles total at most $5\sqrt3/11<\pi/3$. Modulo 2, every $Z_x$ here is the same element of order three and conjugation inverts it. The signs sum to 1 modulo 3, so precisely two are positive. If $i,k\equiv2\bmod5$, then $Z_i Z_k\equiv3$ and $Z_i\overline{Z_k}\equiv2\bmod5$. The coefficient of $\zeta$ on the right would be $-3$ or 2 modulo 5, neither equal to 3.

Let $n_b$ count $B$ inputs not $2\bmod5$. A $B$ input in $\mathcal U$ is $1,2$ or $3\bmod5$ by evaluating $F$. If 1 or 3, its link is $1\bmod5$. Allowing at most $Z/2$ inputs outside $\mathcal U$ and at most $Z/2$ links in $S_+$, then allowing $E$ and the exceptions in Section 5.1, we get
$$
 n_b\le Z+D_0/2+3+O .
$$
After the $B$ rows themselves there remain at least $3b-Z$ copies at $\mathcal V$. The $e$ rows using two $\mathcal V$ and one $\mathcal U$ must each use a link from one of those $n_b$ inputs. They use at most $2(3n_b+D_0)$ copies at $\mathcal V$ in total. All remaining copies there cost at most three copies per unit of $Y$. Indeed a $C$ or $D$ using $\mathcal V$ has an excess of at least one, the auxiliary charge in a pair uses a prime outside $\mathcal V$, and any remaining $e$ using $\mathcal V$ has weight at least three and uses at most three such copies. Other sources pay full weight. Thus
$$
                 3b\le 3Y+7Z+5D_0+6O+18 .                         \tag{11}
$$

### 5.3. Paired rows modulo 5

For $x$ of type $C$, $y$ counted by $e$, and $i,k,l$ of type $A$, suppose
$$
         F(x)=F(i)R,\qquad F(y)=F(k)F(l)R
$$
where $R$ is a regular prime outside $\mathcal U\cup\mathcal V$. Write $\eta(t)={\bf1}_{t\not\equiv1\bmod5}$. We claim
$$
      \eta(i)+3\eta(x)+3\eta(k)+3\eta(l)+9\eta(y)\ge7 .              \tag{12}
$$
Choose the conjugate of $Z_x$ if necessary so its factor over $F(i)$ agrees with $Z_i$ up to a unit. Orient $Z_y$ to match the factor over $R$ in that choice. Unique factorization, with the same unit and multiplicity argument as above, gives
$$
        Z_i Z_y^\epsilon= Z_x^\rho Z_k^\beta Z_l^\gamma .
$$
Modulo 2, $1+\epsilon\equiv\rho+\beta+\gamma\bmod3$. If $\epsilon=-$, the right signs all agree. All negative is impossible since $y>k$ gives $\lambda(y)<\lambda(k)$. If $\epsilon=+$, precisely one right sign is positive. It cannot be at $x$ since $x>i$. We may take it at $k$, in which case $\lambda(k)>\lambda(i)$ forces $i>5$.

Modulo 5 we work in $\mathbb F_{25}$ since $X^2-X+1$ is irreducible. The powers of $1+\zeta$ have period 24. The exponents giving $Z_t$ for $t=0,1,2,3,4$ are $20,1,3,17,16$, respectively, as checked by multiplication. Write $l_t$ for this table at $t\bmod5$. Conjugation multiplies exponents by 5. Taking norms and using $R\not\equiv1\bmod5$ gives $l_i\not\equiv l_x\bmod4$.

If $y\not\equiv1\bmod5$ we already have (12). Otherwise the entire finite check is as follows. Loop over residues $0\le i,k,l\le4$ and $1\le x\le4$ since $F(5)$ is prime. Apply the norm restriction and the indicated test modulo 24.

| Signs $(\epsilon,\rho,\beta,\gamma)$ | Test | Ordered tuples | Minimum in (12) |
|---|---|---:|---:|
| $(-,+,+,+)$ | $l_i+5=l_x+l_k+l_l$ | 11 | 7 |
| $(+,-,+,-)$ | $i\ne0$ and $l_i+1=5l_x+l_k+5l_l$ | 5 | 9 |

The table and the exhaustive check in the accompanying script prove (12).

### 5.4. Counting the pairs

Call $x$ eligible if $F(x)=F(i)R$ as in Section 5.3 and its largest link is not shared with a $D$ input. Its largest link must be $R$ by Section 2. All these $R$ are distinct. Let $C_*$ count eligible $x$, and let $M_*$ count pairs $(x,y)$ satisfying Section 5.3 with $x$ eligible. Put
$$
                B_0=Z/4+D_0/2+3+O.
$$
We have
$$
 \begin{aligned}
 C_*&\ge c-Y-J-B_0,\\
 M_*&\ge 3c-4Y-3J-3B_0.                                      \tag{13}
 \end{aligned}
$$
For the first count discard the $J\le T_0$ inputs in a shared $C,D$ pair. Other $C$ inputs lacking the shape of one $\mathcal U$ factor and one outside both sets have weight at least three. This costs at least one in $Y$ per such input. Among the remaining links at most $Z/4$ are in $S_+$ outside both sets, and the other irregular links are bounded by $D_0/2+3+O$ as before.

For the second count each eligible $R$ has three more copies to fill. A $y$ of the indicated shape fills one of these and pairs with only one $x$. Unmatched slots total at most $Y$. Indeed no eligible $R$ can be the auxiliary copy $H$ paid for in a pair. For mixed pairs, $H$ is absent from all links. For $(D,D)$ pairs both roots below $H$ are even as $z$ is even, so $H$ is not a $C$ link either.

If a $D$ supplies a slot, it does so at its smaller prime, by eligibility. A different $C$ supplying a slot does so at its smaller prime by uniqueness of $C$ links. In both cases the slot carries weight two and the largest link covers at least one of the basic two units. If an auxiliary deduction is made, the largest link covers the full basic two and that deduction cannot touch the slot. Thus at least one excess unit in $Y$ pays for the slot. An unmatched $e$ row using one slot has weight at least three. One using $k\ge2$ slots has weight at least $2k\ge2+k$. Other sources of copies at these primes are fully covered by the excess. This proves (13).

Let $G$ count primes in $S_-$ congruent to 1 modulo 5, so $s-P-G$ counts the others. For one eligible $x$ with $r\le3$ partners let $A_x=\eta(i)+3\eta(x)$. Then $A_x\ge1$ by taking norms modulo 5, since $R\not\equiv1\bmod5$. Summing (12) gives
$$
 A_x+\sum_{\text{partners }y}\big(\eta(k)+\eta(l)+3\eta(y)\big)
        \ge 7r/3+(1-r/3)A_x\ge 1+2r.
$$
Each $A$ input $i$ can appear across the left sides at most $v_{F(i)}(N)-1$ times, since it already supplies one copy of its own link. Those allowances above three sum to at most $D_0$. All $x,y$ occur at most once in the grouped sums. This proves
$$
                 C_*+2M_*\le3(s-P-G)+D_0.                          \tag{14}
$$

### 5.5. Fourth powers supply the opposite constraint

We show
$$
       2G\ge3t-\tfrac32 D_0-\tfrac{15}4 O-2g-4L_0+(J+j)-2.             \tag{15}
$$
Start with primes $q\in T$ of exponent four and residue $1\bmod3$. At most $D_0/2+O/4$ members of $T$ are omitted. Indeed a prime of $T$ of residue 2 modulo 3 receives nothing from squared inputs and thus uses at least four copies counted by $O$.

The output $\Phi_5(q)$ is $2\bmod3$, and every prime factor is 5 or $1\bmod5$ by the order of $q$. At most $O$ such outputs have any factor outside $S_-$, since none use 3. Each remaining output has an odd number of factors with multiplicity. Count three copies per output, losing two if $\Phi_5(q)=x$ is prime. Allow two more lost copies overall for 5 itself in $S_-$.

To bound the prime outputs, set $z=q-1$. Modulo $F(z)=q^2-q+1$ we have $q^2\equiv q-1,\ q^3\equiv-1$ and $x\equiv z$. Thus $F(z)$ is a proper divisor of $F(x)$. Unless $x$ is counted by $g$, the integer $F(z)$ has at most two prime factors with multiplicity. Its largest factor $H$ then exceeds $z$ and is different from 3 since $z\equiv0\bmod6$. Both roots $z,H-1-z$ are even, so $H$ cannot be a largest link of $A,B,C$, whose inputs are odd and below the link. Each such $H$ arises from at most two $q$ since $z<H$. The two roots are also both $0\bmod6$, since $H\equiv1\bmod6$. This excludes every extra prime forced by mixed pairs in (3). Each of those has a root below the prime congruent to $4$ or $3\bmod6$, by reducing (3)'s positive root which is less than twice the prime. By (10) and its proof, at least $I+(J+j)/4$ of the $L_0+I$ places are thus unavailable. Prime outputs are distinct by strict increase and therefore number at most $g+2L_0-(J+j)/2$. This proves (15).

## 6. Final certificates

All decimals below are exact rationals. Set $R_0=21c-9(s-P)+13.5t$. Combining (13), (14) and (15) gives
$$
 \begin{aligned}
 R_0\le{}&27Y+16.5J-4.5j+5.25Z+20.25D_0+37.875O\\
          &+9g+18L_0+72.                                       \tag{16}
 \end{aligned}
$$
The identity used in both cases is
$$
 \begin{aligned}
 27m={}&237D_0-25.5O+583.5L_0-105.75W+29R_0\\
       &+369.75b+78d+264f+186g+288 .                                \tag{17}
 \end{aligned}
$$
Use (16) and (11), with $W=Y+Z+2T_0$. Then
$$
 \begin{aligned}
 27m\le{}&1440.5D_0+1812.375O+1105.5L_0+1047Y+909.25Z\\
         &+267J-130.5j-211.5K+78d+264f+447g+4594.5 .                         \tag{18}
 \end{aligned}
$$
By (7),
$$
 \Delta=21D_0+29H_0+6O+6L_0-3d+Y+Z+2T_0+f+4g .
$$
We claim that the variable part of (18) is bounded by $1134\Delta$. For $D_0,H_0,O,Z,f,g$ compare coefficients directly. For the remaining terms use (10). Write $J=j+j'$ and
$$
      L_0=u_0+K+j/2+j'/4+\ell,\qquad Y=j'+y',\qquad d=u_0+j+j'+2K
$$
with nonnegative $\ell,y'$. The coefficients are as follows.

| Source | $u_0$ | $K$ | $j$ | $j'$ | $\ell$ | $y'$ |
|---|---:|---:|---:|---:|---:|---:|
| Right side of (18) | 1183.5 | 1050 | 767.25 | 1668.375 | 1105.5 | 1047 |
| $\Delta$ | 3 | 2 | 2 | 1.5 | 6 | 1 |

The largest ratio in the table is $1668.375/1.5=1112.25$. This gives $27m\le1134\Delta+4594.5$, hence $42\Delta\ge m-170\frac16$ and $42\Omega-113m\ge7\frac16$. Rounding up proves the first part of (9).

### When 3 is absent

Here $P=b=d=f=h=0$ and $I=J=K=0$. The set $\mathcal V$ is empty, and every copy at $T$ or $E$ outside $\mathcal U$ has weight two. Hence (13) improves to
$$
  C_*\ge c-Y/2-B_1,\qquad M_*\ge3c-2Y-3B_1,\quad B_1=D_0/2+3+O.
$$
For clarity, count the losses from $3c$ jointly. An irregular largest link costs at most three slots of its own. A $C$ without a $\mathcal U$ factor costs two excess units and can spoil at most four slots including its own three, since only its smaller prime may be a different $C$ link. In fact any $C$ using a different eligible link must lack a $\mathcal U$ factor. An unmatched $e$ using $k\ge2$ outside copies costs $2(k-1)$ excess units and spoils at most $k$ slots. A row with just one outside copy at an eligible link is matched. The remaining sources pay full weight. Thus the losses are at most $2Y+3B_1$.

In (14) replace $D_0$ by $Z/2=m(\mathcal U)-4a+3$, since this covers all excesses above four within $\mathcal U$, even allowing the loss of three at $E$. Combining this with (15) gives
$$
 R_0\le 13.5Y+1.5Z+17.25D_0+37.875O+9g+18L_0+72.
$$
Substitution in (17) with $Y+Z=W$ gives
$$
 \begin{aligned}
 27m &\le 737.25D_0+1072.875O+1105.5L_0+285.75W+447g+2376\\
     &\le 285.75\Delta+2376 .
 \end{aligned}
$$
Here the coefficient of $Z$ before bounding by the coefficient of $Y$ is $-62.25$. Therefore $127\Delta\ge12m-1056$, which yields the second assertion of (9). $\square$

These inequalities still allow unbounded numbers of prime factors. They give necessary conditions and leave the existence problem open.

[Verification script](source/Reserve-source/verify.mjs) runs with modern JavaScript using `node verify.mjs`. It checks the coefficient identities, residue cases and sample collisions. The sample is supplementary. No finite cutoff is used in the inequalities.
