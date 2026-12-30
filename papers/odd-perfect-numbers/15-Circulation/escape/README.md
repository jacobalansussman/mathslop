# An Euler excursion bound from the two remaining cofactors

Jacob Sussman · AI-assisted research draft for review · 30 December 2026

The [earlier Euler excursion notes, Module 154](https://github.com/jacobalansussman/mathslop/blob/8e5db00e53df101d8b14025a35bc8cea644c421a/papers/odd-perfect-numbers/11-Results/2050.md) report a bound of $39/116$ for the stationary mass of an Euler prime of exponent one. We propose the upper bound $1/3$, with a precise arithmetic alternative for equality. This is a deduction about a hypothetical odd perfect number. It does not prove nonexistence. The argument below includes its own derivation of the drift identity.

## 1. Statement

Suppose $N$ is odd perfect, with Euler prime $q$ of exponent one. Let $a_i=v_i(N)$ and $s_i=\sigma(i^{a_i})$ for each prime $i$ of $N$. Choose a copy of a demanded prime $i$ uniformly and follow it to its supplier $j$, so $P_{ij}=v_i(s_j)/a_i$. Write $\pi$ for its stationary distribution. The prime $q$ has a unique supplier $p$, and we write $a=a_p$. Put $X=N/(qp^a)$.

**Proposed dichotomy.** Exactly one of the following occurs.

* $N>q^3$ and $\displaystyle\pi_q\le\frac{1}{3+\log 3/\log q}$.
* The chain cycles from $q$ to $p$ to the primes of $X$ and then straight back to $q$. In that case $\pi_q=1/3$, $N<q^3/2$, and
$$
 \sigma(p^a)=q,\qquad (q+1)/2=X,\qquad \sigma(X)=p^a.            \tag{1}
$$

Section 4 gives a further restriction on (1) via the odd prime divisors of $X$. Section 5 derives the proposed bound $q^3<2.00000021 N$ for the Euler prime in all cases. Neither alternative has been eliminated in general.

## 2. Two simultaneous divisibilities

Set
$$
 k=v_p(q+1),\quad C=\frac{q+1}{2p^k},\quad m=\frac{\sigma(p^a)}q.
$$
Here $k\le a$, and $m$ is odd, coprime to $p$, and coprime to $q$ since $q$ has exponent one. Multiplicativity gives
$$
 (q+1)qm\,\sigma(X)=2qp^a X,\qquad
 p^{a-k}X=Cm\,\sigma(X).
$$
Since $Cm$ is coprime to $p$, there is an odd positive integer $W$ such that
$$
 X=CmW,\qquad \sigma(X)=p^{a-k}W.                              \tag{2}
$$
This retains the product $Cm$ even if those factors share primes.

Put $b_i=\log(s_i/i^{a_i})$. We have
$$
 \frac{N}{q^3}=\frac{q+1}{2q}\frac{m^2 W}{p^k}\exp(-b_p).      \tag{3}
$$
For $k>0$ the factor $m$ is large. Indeed
$$
 (p-1)m=1+t p^k
$$
for a positive odd $t$, since $q\equiv-1\bmod p^k$ and $(p-1)qm=p^{a+1}-1$. Reduction modulo $p-1$ gives $t\ge p-2$. For $p=3$ we even have $t\ge3$. Otherwise $2m=3^k+1$ would divide $3^{a+1}-1$, impossible since $3$ has order $2k$ modulo $3^k+1$ and $a+1$ is odd. Indeed its order divides $2k$ and cannot be at most $k$ by size.

For $k=1$ we have $m\equiv-1\bmod p$ and $m$ odd, so $m\ge2p-1$. For $k\ge2$, use $m>t p^k/(p-1)$. As $\exp(-b_p)>(p-1)/p$, these give
$$
 \frac{m^2}{p^k}\exp(-b_p)>
 \begin{cases}
 (2p-1)^2(p-1)/p^2,& k=1,\\
 t^2 p^{k-1}/(p-1),& k\ge2.
 \end{cases}
$$
Both right sides exceed 3 for all odd primes $p$ under the stated bounds on $t$. If $k=0$ and $m>1$, then $m\ge3$ and the same strict lower bound follows. Finally, for $m=1$ we must have $k=0$, and if $W>1$ then $W\ge3$, giving $W\exp(-b_p)>2$. Hence (3) yields $N>q^3$ unless $m=W=1$. When $m=W=1$ equations (1) follow, and $p^a<q-1$ gives $N<q^3/2$.

## 3. The length of the excursion

The chain is irreducible. Otherwise a nonempty proper closed set of primes has exact component product $U$ satisfying $U\mid\sigma(U)$ by closure under suppliers. This conflicts with $1<\sigma(U)/U<2$, the upper inequality following by strict growth of abundancy under proper divisibility. Thus the hitting times below have finite mean. A bounded length path to $q$ exists with positive probability from every state, giving a geometric tail over repeated blocks.

Let $t_i$ denote expected time to hit $q$ starting at $i$, counting time zero. In particular $t_q=0$, and $t_i=1+(Pt)_i$ off $q$. The mean positive return time $L$ starting at $q$ is $1+(Pt)_q$, so $(I-P)t={\bf1}-L{\bf1}_q$. Multiplying by $\pi$ gives $L=1/\pi_q$.

Let $h_i=a_i\log i$. Factoring all divisor sums gives
$$
 (h^\top P)_i=h_i+b_i-(\log2){\bf1}_{i=q},\qquad \sum_i b_i=\log2 .
$$
Multiply the hitting-time equation by $h^\top$ to get
$$
 L\log q=\log N+\sum_{i\ne q} b_i t_i.                        \tag{4}
$$
Use $t_i\ge1$ off $q$ and $t_p\ge2-P_{pq}=2-k/a$. Combining (3) and (4) gives
$$
 q^{L-3}\ge\frac{m^2 W}{p^k}\exp\!\left(-\frac{k}{a}b_p\right).
$$
The right side is at least 3 outside $m=W=1$, by Section 2 when $m>1$, and directly when $m=1$, $W>1$. In (1), every prime of $X$ is supplied in full by $q$, and all copies of $p$ are supplied by primes of $X$. The first return to $q$ then occurs at step three with certainty.

## 4. A radical obstruction in the possible equality case

In (1) each exact component $x^d$ of $X$ satisfies $\sigma(x^d)=p^{e_x}$ with $e_x\ge1$. Reducing modulo $p$ gives $x^{d+1}\equiv1\bmod p$. Since $q=\sigma(p^a)\equiv1\bmod p$ we also have $X\equiv1\bmod p$. Consequently
$$
 X\,\operatorname{rad}(X)\equiv1\bmod p,\qquad
 \operatorname{rad}(X)\equiv1\bmod p.
$$
If every $x$ divided $p-1$, their product would divide $p-1$, impossible as $X>1$. For some $x$ we therefore have $x\nmid p-1$ but $x\mid p^{e_x}-1$, so $e_x>1$.

In fact **all** $e_x$ are odd. An even one would make the geometric sum a square. The [square case of Ljunggren's theorem, Lemma 4](https://math.colgate.edu/~integers/m34/m34.pdf#page=4) with odd length $d+1>1$ gives $x=3$, $d=4$, $p=11$. Then $q=1+11+\dots+11^a\equiv1\bmod3$ since $a$ is even, contradicting $3\mid(q+1)/2$. In particular $X$ has an even number of distinct prime factors by $\sum_x e_x=a$. The exceptional configuration requires at least one odd-base repunit equal to a prime power of odd exponent greater than one, with $x\nmid p-1$. No conjectural classification of those values is assumed.

## 5. Bounding the Euler prime in the exceptional case

In (1) we claim $p>10^7$. Consequently, **in both cases**,
$$
 q^3< \frac{20\,000\,000}{9\,999\,999}\,N.
$$
Indeed (1) gives $q^3/N=2(q/p^a)q/(q+1)<2p/(p-1)$. For an Euler exponent greater than one the cubed prime itself is already less than $N$. This corollary concerns the Euler prime only.

Suppose $p\le10^7$. For each $x^d$ as above, $d+1$ is a prime $\ell$ dividing $p-1$. To check this, $p$ cannot divide $d+1$, since otherwise the sum of length $p$ divides $p^{e_x}$. Reducing that sum modulo $p$ forces $x\equiv1\bmod p$, and binomial expansion then gives valuation exactly one, impossible as the sum exceeds $p$. If $d+1=uv$ with $u,v>1$, split the sum as the product of a length-$u$ sum at $x$ and a length-$v$ sum at $x^u$. Both are divisible by $p$, so $x^u\equiv1\bmod p$ and $p\mid v$, again impossible. The order of $x$ modulo $p$ is now $\ell$, since $x\equiv1\bmod p$ would force $p\mid\ell$.

For $e_x>1$, apply [Bugeaud and Mihăilescu, Lemma 3, p. 180](https://journals.msp.org/mscand/article/download/659/658#page=4) to the geometric sum. All listed exceptions are absent by odd base, odd length and Section 4. We obtain $x\ge M=10^6$ and $\ell\ge29$. Such a factor exists by Section 4, so $p\ge59$.

For fixed $\ell$, order these bases by increasing size. Since $e_x$ is odd, successive bases $x<y$ have $e_y\ge e_x+2$. Hence
$$
 y^{\ell-1}>(1-1/M)p^{e_y}>p^{3/2}x^{\ell-1}.
$$
The contribution of this length to the logarithm of $\sigma(X)/X$ is at most
$$
 \sum_x \frac1{x-1}\le\frac{1}{M-1}\frac1{1-p^{-3/(2(\ell-1))}}
 \le\frac{1}{M-1}\left(1+\frac{2(\ell-1)}{3\log p}\right).
$$
Here we bounded each logarithm by $\log(x/(x-1))$ and used $\exp(u)\ge1+u$. There are at most 24 distinct lengths, since they are prime divisors of $p-1<2^{24}$. The sum of their $\ell-1$ is at most their product of $\ell$'s, hence at most $(p-1)/2$ since they are all odd. The total contribution for $e_x>1$ is at most
$$
 \frac{24+(p-1)/(3\log p)}{999999}
 \le\frac{24+10^7/48}{999999}<\frac14,
$$
using that $p/\log p$ is increasing here and $\log(10^7)>16$.

For $e_x=1$ the elementary loop in [check.py](check.py) finds no duplicates among the 471 values $\sigma(x^d)\le10^7$ with $x$ odd prime and $d$ positive even. It suffices to start each odd prime $x\le3162$ at $s=1+x+x^2$ and iterate $s\gets x^2s+1+x$ while $s\le10^7$. Thus at most one such base can contribute to $X$ for our fixed $p$, giving a factor less than $3/2$.

But (1) requires
$$
 \frac{\sigma(X)}X=\frac{2p^a}{q+1}>
 2\frac{p-1}{p}\frac{q}{q+1}>\frac{116}{60}
$$
since $q>p\ge59$. This exceeds $(3/2)\exp(1/4)$, as $\log(116/90)\ge 2(116-90)/(116+90)>1/4$. This contradiction proves the claim. This section relies on the published explicit lower bounds for solutions of the geometric-sum equation and a finite check. Sections 1–3 use neither.

## 6. Checks and scope

Run the adjacent [check.py](check.py) with Python 3.12. It tests arithmetic identities and inequalities on local divisor-sum examples, and an independent hitting-time calculation on small chains. The local examples need not extend to odd perfect numbers. These checks are finite and the proof is a draft for review. The restriction to Euler exponent one is essential to the unique-supplier argument in this form.
