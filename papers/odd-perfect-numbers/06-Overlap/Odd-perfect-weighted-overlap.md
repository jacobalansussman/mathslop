# Measuring the size of shared factors in divisor sums

Research draft · 20 December 2026

## What the argument gives

For an odd integer $n$, write $a_q=v_q(n)$, and count the distinct prime components that supply $q$ to odd multiplicity,
$$
h_q=\#\{p\mid n:v_q(\sigma(p^{a_p}))\text{ is odd}\}.
$$
Here and below indices of components are prime. Define
$$
P(n)=\prod_{q\mid n} q^{\min(\lfloor h_q/2\rfloor,\lfloor a_q/2\rfloor)},\qquad
J(n)=\prod_{q^2\parallel n,\ q=3\ \text{or}\ q\equiv1\bmod3}q^2 .
$$
Thus $P(n)^2\mid\gcd(n,\sigma(n))$. Each copy in $P$ needs a pair of different sources. At a fixed target, no source is used twice. Different targets may reuse sources, including the special component. This is a different statistic from the earlier disjoint triples. $J$ accounts for the only square components that can receive factors from other square components. For perfect $N$ with $3\nmid N$, $J(N)=1$, since $q\equiv1\pmod3$ would give $3\mid\sigma(q^2)$.

**Conditional conclusion.** Assume the ordinary rational abc inequality for every positive epsilon, with a constant depending only on epsilon. Then for all sufficiently large odd perfect $N$,
$$
P(N)^8 J(N)\ge N^{1/50}.
$$
If $3\nmid N$, the stronger conclusion is
$$
\boxed{P(N)\ge N^{1/300}.}
$$
There is no upper bound on any exponent in these statements. This note treats abc as a hypothesis. The argument does not give a numerical threshold for sufficiently large.

**Unconditional part.** The exact estimate below has computable error terms. These expose precisely where abc is used. They also give a finite alternative to an asymptotic appeal to abc.

## Exact estimate

All logarithms are natural. Write $N=\pi^e\prod_{p\ne\pi}p^{a_p}$ with $\pi$ the unique prime of odd exponent, and put
$$
L=\log N,\quad c=\log P(N),\quad j=\log J(N),\quad
E=\sum_{p\mid N}\log^+\frac{p^{a_p-1}}{\operatorname{rad}(\sigma(p^{a_p}))},
\qquad T=c+E+1.
$$
Here $\log^+ u=\max(0,\log u)$. A second error $\Delta$ is zero except in the large-supplier case specified below. The claims are
$$
L\le392T+49j+30\Delta+200,\tag{1}
$$
and if $3\nmid N$,
$$
L\le296T+30\Delta+200.\tag{2}
$$

### Size of the odd parts of the factorizations

Let $K(f)$ be the product of the primes of odd valuation in $f$. Then $fK(f)\ge\operatorname{rad}(f)^2$ prime by prime. For $f_p=\sigma(p^{a_p})$ this gives
$$
\log K(f_p)\ge (a_p-2)\log p-2E_p-\log(f_p/p^{a_p}),
$$
where $E_p$ is the corresponding summand in $E$. The last logarithms sum to $\log 2$. Perfection gives the exact identity
$$
\prod_p K(f_p)=2\pi P(N)^2.
$$
Indeed the parity of $h_q$ is that of $a_q$ for odd $q$, and $h_q\le a_q$. The prime 2 occurs once. Thus for any subset of components
$$
\sum (a_p-2)\log p\le\log\pi+2T.\tag{3}
$$
If $e=1$, exactly one component supplies $\pi$. A subset omitting this supplier can drop $\log\pi$ in (3).

Let $X$ be the logarithm of the product of all exact square components. Their odd divisor sums have prime factors only at 3 or at primes congruent to 1 modulo 3, by multiplicative order. Since their product divides $N$, the square components can send at most $j$ of logarithmic size to other squares.

### The special exponent and the square supplier

If $e\ge5$, denote by $Y$ the log product of nonspecial components of exponent at least 4 and put $Z=e\log\pi$. Equation (3) gives $Y/2+2Z/5\le2T$. Also $X\le Y+Z+j$, so $L\le10T+j$.

Now let $e=1$ and $Z=\log\pi$. If a square $p^2$ supplies $\pi$, then $Y\le4T$ from (3) excluding this supplier. Also $p\nmid\pi+1$. Otherwise $\pi$ and $(p^2+p+1)/\pi$ would both be odd and congruent to $-1$ modulo $p$, hence each at least $2p-1$, impossible. Thus either $p^2$ is counted by $J$, or the whole $p^2$ must be supplied by the higher nonspecial powers. Consequently $2\log p\le j+Y+\log2$. Using $Z\le2\log p+\log2$ and $X\le Y+Z+j$ gives $L\le4Y+3j+4\log2$.

### The unique higher supplier

Suppose $e=1$ and $p^a$ supplies $\pi$, with $a\ge4$. Redefine $Y$ to exclude $p^a$ from the higher nonspecial powers. Write
$$
b=\log p,\quad W=ab,\quad A=N/(p^a\pi),\quad H=\log A=X+Y,\quad d=\sigma(p^a)/\pi.
$$
Equations (3) with and without this supplier, and the fact that the squares cannot supply $\pi$, give
$$
Y\le4T,\quad W-2b+Y/2\le Z+2T,\quad
X\le W+Y+j,\quad L\le3W+2Y+j+\log2.\tag{4}
$$
In particular $\log d\le2b+2T-Y/2+\log2$. If $\pi<\sqrt p$, then $(a-5/2)b\le2T$, giving $W\le6T$.

### Small supplier exponents

Take $a=4,6,8$ and $\pi\ge\sqrt p$. Remove $p^a$, $\pi$ and every exact square $r^2$ supplying $p$. At most $a$ such squares occur, each with $r\ge\sqrt{p/2}$ since $p\le r^2+r+1<2r^2$. Call the retained integer $B$. The retained squares send to neither $p$ nor $\pi$, so their product is at most $\exp(Y+j)$. Thus $\log B\le2Y+j$.

Every proper divisor of $N$ is deficient. Using $I(u)=\sigma(u)/u$ and $1-1/I(q^v)<1/q$ gives
$$
1/B\le2-I(B)\le 2\sum_{q\text{ removed}}1/q\le 27/\sqrt p.
$$
Therefore $b\le4Y+2j+2\log27$. Substitution in (4) yields
$$
L\le (12a+2)Y+(6a+1)j+6a\log27+\log2.
$$
This proves (1) in these cases and (2) for $a=4,6$.

For $a=8$ and $3\nmid N$, we have $p\not\equiv1\pmod3$, since otherwise $3\mid\sigma(p^8)$. Hence no square supplies $p$. Put $p^t\parallel\pi+1$, allowing $t=0$. For $t>0$, reduction of $d\pi=1+p+\cdots+p^8$ modulo $p^t$ shows $d\ge p^t/2$ since $t\le8$. Also $\pi\ge p^t/2$, so $2tb\le W+3\log2$ (also true for $t=0$). All remaining copies of $p$ come from the other higher powers. It follows that $W\le tb+Y+\log2$, hence $W\le2Y+5\log2$. This closes (2) for $a=8$.

### Large supplier exponents and the second abc input

Let $a\ge10$. Put $t=v_p(\pi+1)\le a$. The following sum adapts the identity in Odd-perfect-abc.pdf to a supplier of the special prime, regardless of whether that prime is largest.
$$
u=p^{a+1-t},\quad v=\frac{(p-1)d-1}{p^t},\quad
w=\frac{(p-1)d(\pi+1)}{p^t},\qquad u+v=w.
$$
Here $p\nmid d$, and subtracting $p^{a+1}$ from $(p-1)d(\pi+1)$ proves $v$ is a positive integer coprime to $p$. Define
$$
\Delta=\log^+\frac{w}{\operatorname{rad}(uvw)}
$$
in this case only. The product $d(\pi+1)/p^t$ divides $2A$ by perfection. Since $A$ is a square,
$$
\operatorname{rad}(uvw)\le p\,v\,2p\sqrt A.
$$
Use $w\ge u$ and $v\le pd/p^t$ to obtain $W\le2b+\log d+H/2+\log2+\Delta$. Substituting (4) and $H\le W+2Y+j$ yields
$$
(1/2-4/a)W\le 2T+Y/2+j/2+2\log2+\Delta.
$$
The left coefficient is at least $1/10$. Thus $L\le128T+16j+30\Delta+61$. This finishes the unconditional estimates.

## Where abc enters

Assume for every $\epsilon>0$ that coprime $x+y=z$ in positive integers implies $z\le C_\epsilon\operatorname{rad}(xyz)^{1+\epsilon}$. Then $\log^+(z/\operatorname{rad}(xyz))\le\epsilon\log z+O_\epsilon(1)$.

Apply this first to $1+(p^{a_p+1}-1)=p^{a_p+1}$. Its radical is at most $p^2\operatorname{rad}(f_p)$, so $E\le 2\epsilon L+O_\epsilon(\omega(N))$. The factorial lower bound $N\ge\omega(N)!$ gives $\omega(N)=o(L)$. Hence $E=o(L)$. In the second application, $w\le2pA\le2N$, so $\Delta=o(L)$ as well. Equations (1) and (2) now give the claimed exponents with slack. This argument does not require a uniform constant in epsilon.

## Which sources actually have to contribute?

The bounds still hold if $P$ is replaced by $P_4$, where each pair must use at least one source with exponent at least 4. At each target take as many such disjoint pairs as possible subject to the original cap. Indeed, for $N$ pair the odd hits arbitrarily leaving just one unpaired at $\pi$ and the single hit at 2. Discard all pairs containing no high source. The product of $K(f_p)$ over **any subset of the high sources** is then at most $2\pi P_4(N)^2$. If $e=1$ and the supplier of $\pi$ is left out, the factor $\pi$ disappears. These are exactly the subset bounds required in the proof. The deletion argument below applies to $P_4$ as well.

In particular suppose that $3,5\nmid N$ and every prime exponent is at most 4. A fourth-power source sends primes congruent to 1 modulo 5, since 5 itself is excluded. Such a target cannot have exponent 4 or its own divisor sum would be divisible by 5. The special exponent is 1 so the special prime cannot be paired as a target. Thus $P_4(N)$ is **squarefree** and consists of targets of exponent 2. Each target has one source of exponent 4 and another of exponent 4 or the special prime, since a square source would force the target to be 1 modulo 3 and hence force 3 into $N$. In this case the conditional lower bound $N^{1/300}$ concerns a product of distinct primes.

## Returning to the denominator question

For $k=\omega(N)\ge 6$, take the six smallest full powers in order of size and consider deleting one of them. For each target in $P(N)$ fix disjoint pairs of sources witnessing its exponent. Each pair can be destroyed by at most three deletions, of its two sources and its target. For $J$ each term is destroyed by at most one. Averaging their logarithms gives some deletion $m=N/x$ with
$$
P(m)^8 J(m)\ge\sqrt{P(N)^8J(N)}.
$$
For $3\nmid N$ the same choice has $P(m)\ge\sqrt{P(N)}$. Here $m$ is odd and deficient, $4\nmid\sigma(m)$, and $D(m)=\sigma(x)/\gcd(2,\sigma(x))<3x/2$ by coprimality.

If $k\ge22$ and $N>10^{1500}$, the same deletion necessarily violates the original cubic bound. Indeed $x\le N^{1/(k-5)}$. Also $\operatorname{rad}(N)\le\sqrt{N\pi}$ and $\pi^2\le2N$ since $\sigma(\pi^e)$ divides $2N/\pi^e$. Thus
$$
\frac{m}{\operatorname{rad}(m)D(m)^3}>
\frac{N^{1/4-4/(k-5)}}{5}\ge\frac{N^{1/68}}{5}>10^{16}.
$$
Under abc, sufficiently large such deletions must have $P(m)^8J(m)\ge m^{1/100}$, or $P(m)\ge m^{1/600}$ in the case without 3.

**Open direction.** This identifies a specific type of large cancellation to exclude. It gives no upper bound on $P$ or $J$, and the $J$ term may dominate when 3 is present. The paired primes may be few with high valuations. A possible next step is to bound the contribution to $P$ from one very high target by exploiting distinct roots of unity among its suppliers. No example violating the proposed bound, contradiction, or new reverse implication for Ore's conjecture has been obtained.

## Reproduction and status

Run verify_weighted.py with ordinary Python 3. The program checks local identities on 126 component cases, 150 choices of a prime supplied exactly once, 20,736 small deletion patterns, and the final coefficient arithmetic. No sample is an odd perfect number. The general argument above is a proof draft for independent checking. No Lean or priority claim. The earlier overlap and disjoint-triple programs were also rerun successfully. Their numerical certificates are independent of this argument.
