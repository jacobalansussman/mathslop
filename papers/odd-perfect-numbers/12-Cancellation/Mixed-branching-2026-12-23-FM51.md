# Mixed square and fourth-power cancellation with unrestricted branching

23 December 2026 · FM51 · ChatGPT research draft for Jacob A. Sussman's MathSlop project

[Series](README.md) · [Two choices](Two-reciprocal-returns-2026-12-23-FM48.md) · [One-way links](One-way-links-2026-12-23-FM49.md) · [Sieve](One-arrow-sieve-2026-12-23-FM50.md) · [Cycle overlap](cycle-overlap/) · [Checker](verify_FM51_20261223.py) · [Output](Mixed-branching-2026-12-23-FM51.log)

## The result

Suppose $N$ is odd and $\sigma(N)=2N$. Write $p^{a_p}\parallel N$, $n_p=a_p+1$, $S_p=G_{n_p}(p)$, where $G_n(X)=1+X+\cdots+X^{n-1}$. For odd primes let $M_{pq}=v_q(S_p)$. Multiplicativity gives

$$
\sum_{p\mid N}M_{pq}=a_q
$$

with zero on the right off the support. One row has an even sum, of 2-valuation one. Its base $Q$ has odd exponent $\alpha$. Pairing successive summands gives $Q\equiv\alpha\equiv1\bmod4$, so $n_Q=2k$ with $k$ odd. All other primes are called regular.

Draw $p\to q$ when $M_{pq}>0$. A reciprocal pair has both directions. Count by $r$ the arrows without a reverse, once per ordered pair, regardless of multiplicity. **All reciprocal pairs are kept, at every degree.** Let

* $L$ consist of the regular primes of exponent 2 or 4,
* $H$ consist of the other regular primes, and $h=|H|$,
* $D$ count distinct members of $L$ with at least one reciprocal neighbor in $H$.

The Euler prime belongs to neither set. Write $B=r+h+D$.

**Theorem 1.** With no bound on the primes, exponents, number of suppliers, or number of returns per row,

$$
\boxed{\quad \omega(N)\le 760+612B. \quad} \tag{1}
$$

For $Q\ne5$ the constant 760 can be replaced by 701. In particular, **at each fixed bound on the number of one-way arrows, there are only finitely many odd perfect numbers with every regular exponent in $\{2,4\}$**, even as the Euler prime and its exponent vary. Section 5 gives an elementary effective bound. In the full problem, (1) forces a linear cost in one-way arrows, larger regular exponents or their distinct low-exponent neighbors. Section 6 bounds the last cost by divisor counts and a more specific shared incidence count.

**Theorem 2.** If all regular lengths $n_p$ are prime, of any sizes, then

$$
\boxed{\qquad \tau(k)\le 2r+2.\qquad} \tag{2}
$$

Here $\tau$ counts positive divisors. There is also an unrestricted version in §1. Neither theorem requires abc, a hypothesis on proof complexity, or any classification of perfect powers.

FM48 bounded the number of links left after retaining two reciprocal choices per row. The case of three or more neighbors is significant because that earlier cost can grow even when $r$ stays fixed. Two difficulties arise together. The Euler row can have many factors, and even regular rows of exponent four might repeatedly branch through three square neighbors. We treat both.

These are informal proofs for review. No priority, formal verification, unrestricted finiteness, or nonexistence claim is made.

## 1. A test at every even order in the Euler row

Call an odd target $x$ of $Q$ admissible for this section if

1. $x\to Q$, and every other output $y$ of $x$ returns to $x$,
2. each such other $y$ has squarefree order modulo $x$,
3. $Q\nmid n_x$ or $n_x=Q$.

Let $b_0$ count all other odd targets of $Q$. We prove

$$
\tau(k)-1\le b_0+\omega(k),\qquad \tau(k)\le2b_0+2. \tag{3}
$$

When all regular lengths are prime, the order in condition 2 divides $n_y$ and condition 3 is automatic. Each failure of condition 1 uses a different one-way link, either $Q\to x$ or an arrow from $x$. Thus $b_0\le r$ in this case. More generally, in the notation of (1), put aside targets in $H$, targets lacking a return, and returning targets in $L$ with either a one-way output or a reciprocal neighbor in $H$. At most $B$ targets are put aside. All remaining targets are admissible. This gives $\tau(k)\le2B+2$.

**Why even orders matter.** For $d>1$ dividing $k$, put $m=2d$, $T=d/\operatorname{rad}(d)$, and $P=\Phi_m(Q)$, the cyclotomic value. The identity $\Phi_m(X)=\Phi_{\operatorname{rad}(m)}(X^T)$ and the linear coefficient $-\mu(\operatorname{rad}(m))=\pm1$ give

$$
v_Q(P-1)=v_Q(P^{Q-1}-1)=T. \tag{4}
$$

These polynomial facts follow by expanding the divisor product for $\Phi_m$, with $\mu$ the Möbius function. The value $P$ is odd since it divides $Q^d+1$ along with the separate factor $Q+1$ and $d$ is odd.

Take an admissible $x\mid P$ with $\operatorname{ord}_x Q=m$, called primitive here. Write $b=M_{xQ}$ and $S_x=Q^b C$. Each prime in $C$ has squarefree order modulo $x$. Since $Q^b C\equiv1\bmod x$, the order $m/\gcd(m,b)$ of $Q^b$ is squarefree **and odd**. Indeed all other returning rows have odd length, and taking products and powers preserves the common odd squarefree exponent. Consequently

$$
2T\mid b. \tag{5}
$$

The exceptional choice $n_x=Q$ would give $b=1$, since $Q\mid G_Q(x)$ requires $x\equiv1\bmod Q$ and then the valuation is one. Thus $Q\nmid n_x$. From $Q^b\mid x^{n_x}-1$, the order of $x$ modulo $Q$ divides $n_x$ and $Q-1$. Binomial expansion at that order gives $Q^b\mid x^{Q-1}-1$. In particular every admissible primitive factor satisfies

$$
x^{Q-1}\equiv1\pmod {Q^{2T}}. \tag{6}
$$

**The possible extra factor.** For clarity, if an odd prime $z\mid \Phi_m(Q)$ has order $e<m$, then $m=e z^j$ for $j\ge1$ and $v_z(\Phi_m(Q))=1$. Indeed $v_z(Q^{et}-1)=v_z(Q^e-1)+v_z(t)$, by binomial expansion. Only indices divisible by $e$ can contain $z$. Subtracting the contributions of proper divisors of $t$ gives one unit at positive powers of $z$ and zero at other $t>1$. Since $e\mid z-1$, $z$ must be the largest prime divisor of $m$. Thus there is at most one such $z$ in the layer.

If no primitive factor fails admissibility, (4) and (6) force that extra factor $z$, and

$$
v_Q(z^{Q-1}-1)=T.
$$

For fixed $z$ the possible indices are $e z^j$ with fixed $e=\operatorname{ord}_z Q$. The corresponding $T$ increases by the factor $z$ at each step. Hence this explanation works **at most once per $z\mid k$**. All other layers require distinct inadmissible primitive factors because a prime has just one order. This proves the first part of (3). The second follows from $2\omega(k)\le 2^{\omega(k)}\le\tau(k)$, also valid at $k=1$.

This argument charges a factor at its first incompatible precision. Counting the same extra prime freely at all higher indices would lose the bound.

## 2. Counting all the neighbors of one order

Fix any base $p$ in the support. Consider distinct reciprocal neighbors $x\in L$ such that **every** output of $x$ other than $p$ is a returning member of $L$. For $m=\operatorname{ord}_x p$ and $b_x=M_{xp}$,

$$
m\mid n_p,\qquad m\mid 15b_x.
$$

Indeed, reducing $S_x$ modulo $x$ as in §1, each other factor has order dividing 3 or 5. This uses the actual exponent $b_x$ of $p$. Let $X_m$ be the set of these neighbors of order $m$, allowing $m=1$. Their distinct odd product divides $(p^m-1)/2$. Hence

$$
p^{\sum_{x\in X_m}b_x}
 \le\prod_{x\in X_m}S_x
 \le 2\left(\prod_{x\in X_m}x\right)^4
 \le 2\left(\frac{p^m-1}{2}\right)^4 <p^{4m}.
$$

The middle estimate uses the partial abundancy product, at most two. Each payment is a positive multiple of $m/\gcd(m,15)$. In particular $|X_m|<4\gcd(m,15)$ and for **every** $m$,

$$
\boxed{|X_m|\le59.} \tag{7}
$$

For $p=Q$ let $g$ be the total count in (7) over all orders. There are at most $2\tau(k)$ orders, so $g\le236(B+1)$. If $Q=5$, a return from a member of $L$ requires $n_x=5$ and pays $b_x=1$. Hence every such $x$ divides $5^{15}-1$. Their distinct product omits the factor 2, so the same height estimate applied once gives $5^g\le 2((5^{15}-1)/2)^4<5^{60}$, or $g\le59$.

The bound controls whole groups. A size estimate on each $x$ separately would repeat the budget $p^m-1$ for each neighbor.

## 3. A fourth power cannot have three such square neighbors

We prove a local lemma with no graph assumptions. Suppose $x$ is a prime congruent to $7,13$ or $19\bmod30$ and $z,y,w$ are distinct primes congruent to $11\bmod30$. The following system is impossible.

$$
 G_5(x)=zyw,\qquad
 x^2\mid G_3(z),\quad x\mid G_3(y),\quad x\mid G_3(w). \tag{8}
$$

We may arrange $y<w$. The letters retain their roles throughout, with $z$ the doubled supplier.

**One residue for all three.** Each factor has order three modulo $x$, as $x\ne3$. Their product is 1 modulo $x$. The exponents of a chosen cube root are each $1$ or $-1$, and three such signs sum to a multiple of three only when all signs agree. In particular all differences are multiples of $30x$.

Set $s=(y+w-2z)/x$. Expanding the product about $z$ modulo $x^2$, we obtain

$$
 1+x\equiv z^3+xz^2s\equiv1+xz^2s\pmod{x^2}.
$$

Here the doubled payment gives $z^3\equiv1\bmod x^2$. Therefore $s\equiv z\bmod x$, and $30\mid s$. The exact product also gives

$$
 \frac{zyw}{x^3}<\frac76x,\qquad z>x, \tag{9}
$$

since $x\ge7$ and $G_3(z)<(z+1)^2$.

**Case 1. A neighbor below $x$.** Suppose $y<x$. Write

$$
 z=y+ix,\qquad w=y+jx,\qquad t=G_3(y)/x.
$$

Here $i,j$ are positive multiples of 30 and $0<t<y$ since $x\ge y+2$. By (9), $yij<7x^2/6$. The two congruences give

$$
 j-2i\equiv y\pmod x,\qquad
 A=\frac{t+(2y+1)i}{x}\in\mathbb Z_{>0}.
$$

In fact $A=G_3(z)/x^2-i^2$ is odd and is $2$ or $3$ modulo 5, because $z\equiv1\bmod5$ and $5\mid i$. Thus $A\ge3$. Eliminating $2i$ gives

$$
 0<2t+y+2+(2y+1)j\equiv0\pmod x. \tag{10}
$$

Let $m=(2i+y-j)/x$. Its residue is $11x^{-1}\bmod30$, one of $17,23,29$. If $m<0$, then $j>x$ and $yi<7x/6$. Consequently

$$
 A<\frac76\left(2+\frac1{11}+\frac1{30}\right)<3.
$$

If $m>0$, then $m\ge17$, $i>8x$, and $yj<7x/48$. The left side of (10) divided by $x$ is less than

$$
 \frac7{48}\left(2+\frac1{11}+\frac{3+2/11}{30}\right)<1.
$$

Both are impossible, and $m=0$ was excluded by its residue.

**Case 2. All three above $x$.** Put $Y=y/x$, $W=w/x$, $Z=z/x$. The middle of these three numbers exceeds 31 by spacing. Their maximum is less than $7x/(6\cdot31)<x/25$ by (9). Hence $0<|s|<2x/25$, where zero is excluded by $s\equiv z\bmod x$. Define integers

$$
 y=s+ax,\qquad w=s+bx,\qquad z=s+cx,\qquad u=G_3(s)/x.
$$

All $a,b,c$ are positive and congruent to $11x^{-1}\bmod30$. In particular each is at least 17. Also

$$
 s=a+b-2c,\qquad abc<(1+2/25)^3\frac76 x<\frac32x,\qquad
 0<u<|s|/10.
$$

For the last bound use $|s|\ge30$ and $|s|/x<2/25$. Expanding $G_3(z)$ gives two integer multiples of $x$,

$$
 U=u+(2s+1)c,\qquad
 V=2u+(2s+1)(a+b)+s+2=2U+2ux.
$$

For $s>0$,

$$
 0<U<3(a+b)c\le(6/17)abc<x.
$$

For $s<0$ the integer $V$ is strictly negative, since $2u+s+2<0$. But

$$
 |V|<(2(a+b)+1)|s|<(4(a+b)+2)c
 \le(8/17+2/289)abc<x.
$$

This proves (8). The second combination $V$ cancels the large term that spoils the estimate on $U$ when the doubled supplier is large.

## 4. From the local obstruction to the entire graph

Mark a set $E\subseteq L$ consisting of

* endpoints in $L$ of one-way arrows,
* members of $L$ touching $H$ reciprocally,
* 3 and 5 when they belong to $L$, and all members of $L$ supplying either of those **low** primes.

Writing $e=|E|$, the column capacities give $e\le2r+D+10$. For $Q=5$ additionally mark every remaining member of $L$ touching $Q$ reciprocally. This costs at most 59 by §2, since each remaining neighbor has only returning low outputs besides $Q$. In this case set $g'=0$. Otherwise set $g'=g$.

Call the unmarked members of $L$ interior. Every incident link of an interior vertex is reciprocal and no neighbor is in $H$. An interior prime of exponent 2 is not $1\bmod3$ and one of exponent 4 is not $1\bmod5$. Otherwise it supplies 3 or 5 respectively. Such a target is in $L$, in $H$, or is the Euler prime 5, and every case was marked. By the same order test there are no interior pairs of the same exponent.

**Every interior fourth power touches $E$ or $Q$.** Suppose it does not, and call its base $x$. Its neighbors are all interior squares with bases $y$. Each $y$ gets exactly one unit from $x$. Indeed if $x$ supplied two, $y$ could have no other supplier and hence no other target. Then $S_y=x^j$ and $y^2\mid S_x$ would give $S_y^5\equiv1\bmod y^2$. But $(1+y+y^2)^5\equiv1+5y\bmod y^2$, impossible for $y\ne5$.

Thus $S_x$ is a product of distinct such $y$. As $x\mid G_3(y)$ and $y\mid G_5(x)$, the residues are $x\equiv1\bmod3$ and $y\equiv1\bmod5$. With the exclusions above these are exactly the classes in (8). Modulo 3 we have $S_x\equiv2$ and every $y\equiv2$, so the degree is odd. It is at most four by the column at $x$. Degree one would give $y=G_5(x)\equiv1\bmod x$ and $x\mid3$. Degree three requires the incoming split $(2,1,1)$ by the exact same column. This is (8), a contradiction.

Let $s_2,t_4$ count interior square and fourth-power vertices. Let $e_2,e_4$ count their respective incidences to $E\cup\{Q\}$. Distinct reciprocal edges at any vertex consume at least one unit each, so

$$
 t_4\le e_4,\qquad e_2+e_4\le4e+g'.
$$

Each interior square having an interior fourth-power neighbor has degree two by the same fifth-power argument. Any other interior square has at least one boundary incidence. There are at most $4t_4-e_4$ internal edges. Thus

$$
 2s_2\le4t_4-e_4+2e_2,\qquad
 2(s_2+t_4)\le 5e_4+2e_2\le5(4e+g').
$$

In particular $\omega(N)\le1+h+11e+5g'/2$. For $Q\ne5$ this is at most

$$
 1+h+11(2r+D+10)+590(B+1)\le701+612B.
$$

For $Q=5$ it is at most $1+h+11(2r+D+10+59)\le760+612B$. This proves (1).

## 5. Effective finiteness and its precise scope

Take an integer $W\ge\omega(N)$ from (1). For completeness we use the event argument of [FM48, §7](Two-reciprocal-returns-2026-12-23-FM48.md) in a simpler bounded-count form. Define $P_0=1$ and $P_{j+1}=12W P_j^2$. Then

$$
 N<P_{2W}=(12W)^{2^{2W}-1}.
$$

Sort the distinct events $p,p^{n_p}$ by size. At the first multiply a running value $V$, initially 1, by $p/(p-1)$ and at the second by $1-p^{-n_p}$. It ends at 2. Its reduced denominator after $j$ events divides the product of the individual denominators, hence is at most the product of the event sizes so far. Until completion $V\ne2$. If any prime has begun but has not finished, it contributes at most $-1$ to the 2-valuation, and all completed primes contribute at most one together. Otherwise a proper subproduct of the abundancies is below two.

At all stages $V\le3$, since $\prod_{i=3}^\infty(1-i^{-2})=2/3$ bounds the full correction product below. If the previous event product is at most $P_j$, rational separation gives $|\log(V/2)|\ge1/(3P_j)$. Each remaining log change is at most $2/t$ in absolute value for next event $t$. There are at most $2W$ changes, so $t\le12WP_j$. This proves the recurrence and the final bound.

In particular any unbounded sequence from the mixed $\{2,4\}$ class must have $r\to\infty$. Neither an upper bound on $r$ nor any conclusion about infinitely many even perfect numbers follows here.

## 6. Return to unrestricted mixed exponents

The quantity $D$ does not count the product of any shared primes. It can still be large. Here is a second application of the shared-order argument to $D$ itself.

Let $C$ count members of $L$ with at least **two distinct reciprocal neighbors** in $H\cup\{Q\}$. Then

$$
\boxed{\qquad D\le r+C+59\sum_{p\in H}\tau(n_p).\qquad} \tag{11}
$$

Indeed at most $r$ low vertices have a one-way output. Each remaining vertex counted in $D$ outside $C$ has one distinguished high neighbor $p\in H$ and every other target is a returning member of $L$. Apply (7) at $p$, once per order dividing $n_p$. Even the number of possible orders can be replaced by the number of orders actually present.

For example, fixed bounds on $r,h,C$ and the divisor counts of the regular lengths in $H$ suffice for effective finiteness, even with the sizes of those lengths unbounded. More quantitatively, along any sequence with $\omega(N)\to\infty$,

$$
 \liminf\frac{2r+h+C+59\sum_{p\in H}\tau(n_p)}{\omega(N)}\ \ge\ \frac1{612}.
$$

The constants favor short proofs. This estimate is most useful for sparse higher exponents. The obstruction that survives at a shared vertex $x$ with two high outputs $p^b,q^c$ and all remaining outputs returning low primes is

$$
 (p^b q^c)^{15}\equiv1\pmod x.
$$

The two separate orders need not divide $15b$ and $15c$. For example $3\cdot5\equiv1\bmod7$ but neither fifteenth power is 1 there. This example only addresses the modular inference. A completion would still require both return rows and the exact cofactor.

A concrete next target is a bound on the number of distinct common low neighbors for two high rows in terms of their **realized orders**. The precise difficulty is that the two residues can cancel, while a direct gcd estimate counts the same two height budgets repeatedly across different pairs. A bound per pair would also need an aggregate bound across pairs. Large numbers of one-way links and dense high-exponent networks remain separate open cases.

## 7. What must survive a change of representation

The arithmetic transfer from the [recursive ATG](../../recursive-atg/README.md) and [proof geometry](../../analytic-geometry-of-proofs/README.md) programs is to keep the same labels when combining tests, then repeat the test on the remaining ambiguity.

* For fixed rows the full integer column sum detects overspending exactly. For example $v_{31}(G_3(439))=v_{31}(G_5(3257))=2$. Each block fits two remaining units on its own, while their combined payment is four. A linear test on the **joined** payments suffices here.
* In (8) the square neighbors are interchangeable until the column picks a unique doubled supplier. After that, exchanging $y,w$ preserves $s$. The common residue, the doubled supply and the exact product must refer to the same triple. For example $(x,z,y,w)=(7,1451,1031,2081)$ has the correct $(2,1,1)$ valuations and the correct product modulo 49. But $zyw=3113136461$ and $G_5(7)=2801$. Passing the local congruences alone leaves room for this discrepancy.
* The first combination $U$ loses a useful bound for negative $s$. Applying the residue relation again gives $V$, which handles precisely that case. One may sort the two unit suppliers, then check two size cases and two signs in each. There is no iterated enumeration of assignments of all neighboring rows. If the doubled supplier is unspecified there are three choices. A test using only the dimensions of separate linear spans would discard which supplier lifts.
* In (3) one can combine layers in any order because the primitive index is unique and the extra prime must match a single valuation. For the degree estimate one sums **before** estimating heights. In (11) one must guard the removal of other outputs by the condition that their orders divide 15. Removing two interacting high outputs independently is unsound. A nilpotent operator or an unsuccessful search in a smaller space would supply no missing arithmetic implication.

All residue arguments are necessary consequences in integer quotient rings. We keep multiplicities in the integer budgets, including repeated appearances in different layers. No change of characteristic is used to infer exact equality. Given the factor table on $w$ vertices, the incidence counts need at most $w^2$ entries. Local size comparisons use integers of bit length $O(\log N)$, and the formal order and layer counts do not require building a tensor over all combinations. Listing divisors of an input length can cost $\tau(n)$ entries. Forming $\Phi_m(Q)$ naïvely can require $O(m\log Q)$ bits. Neither obtaining the factor table nor enumerating all lengths is asserted efficient in the bit length of the exponents. The finiteness bound itself is extremely large.

## 8. Reproduction and limits

Run the following command with Python 3.9 or later, standard library only, assertions enabled.

```sh
python3 -B verify_FM51_20261223.py
```

Compare stdout with the [recorded output](Mixed-branching-2026-12-23-FM51.log). The checker covers 2,400 even layers, with full small factorizations for 42, checks the order test on actual prime-power payments, and generates 909 triples of primes realizing the required root and product congruences modulo $x^2$. They test the lift identities using both signs and three instances with a smaller neighbor. These triples deliberately relax the exact product. The checker also tests the numerical inequalities and 50,388 finite incidence profiles. The proofs of (1)–(11) are the mathematical arguments above. The tests cover only finite instances and do not certify the universal conclusions.
