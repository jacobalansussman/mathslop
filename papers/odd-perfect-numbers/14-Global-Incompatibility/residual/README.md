# The same exceptional factor at many cyclotomic layers

**Jacob Sussman · AI-assisted proof draft for review · 30 December 2026**

A target prime can recur in many factors of one geometric sum. Counting its copies hides one detail. After those copies are removed, each layer has a prescribed residue. If all the other factors return through short rows, their product has a conflicting residue. The conflict can force **different** exceptions at successive layers, even though the prime removed is always the same.

This supplies a restriction on simultaneous cancellation. It covers a smooth-length case outside the stated bounded-overlap criterion in [ASN5, §3](https://github.com/jacobalansussman/mathslop/blob/364be42a83a93831dc5c118958e6d2b169f36111/papers/odd-perfect-numbers/12-Cancellation/Shared-generations-2026-12-23-ASN5.md). It does not establish the global incompatibility theorem or the square-numerator conjecture. No priority or formal verification is claimed.

## 1. Setting and test

Let $m$ be odd with one prime power of odd exponent and all others of even exponent. Write $S_p=1+p+\cdots+p^{a_p}$ for $p^{a_p}\parallel m$ and $n_p=a_p+1$. Draw arrows $p\to x$ to all odd prime divisors of $S_p$, including unsupported ones. Count one-way arrows between supported primes by $r$ and arrows leaving the support by $u$, ignoring multiplicities. If $\sigma(m)/m=2A/D$ is reduced, $u\le\Omega(A)$, since all copies at unsupported odd primes occur in $A$. In an odd perfect number $u=0$ and all odd columns have sum $a_x$.

Put all supported primes except those of exponent two or four in a set $P$ of size $s$. Other supported primes are low. A low prime is clean if all its arrows have reverses. For $p\in P$ define

$$
L_p=\operatorname{lcm}(15,\{n_z:z\in P,\ z\ne p\}),\qquad
g_p=\gcd(n_p,L_p).
$$

Fix an odd prime $q\ne p$ dividing $n_p$ with $e=\operatorname{ord}_q(p)\mid n_p$. Equivalently $q$ divides both the length and the row sum. For each $1\le j\le v_q(n_p)$ take

$$
 d=e q^j,\quad T_d=d/\operatorname{rad}(d),\quad
 F=\Phi_d(p),\quad C=F/q,\quad \nu=v_p(q^{15}-1).
$$

Call the layer exceptional if at least one prime $x\mid C$ is unsupported, is in $P$, does not return to $p$, or is low and unclean.

**Layer test.** If $T_d>\nu$ and $d>g_p\nu$, then the layer is exceptional. If $\nu=0$, the exception is already forced by the absence of a return from some low factor or by a factor outside the low set. No overlap assumption is needed in this case.

**Proof.** Since $e\mid q-1$, the index $d$ divides $n_p$ and $q$ is its largest prime factor. The number $F$ is odd. For an odd prime $x\ne p$ of order $f=\operatorname{ord}_x(p)$, the only possible indices with $x\mid\Phi_d(p)$ are $d=f$ and $d=fx^k$ for $k\ge1$. At the latter indices the valuation is one. Indeed the valuation of $p^{fh}-1$ is $v_x(p^f-1)+v_x(h)$ by binomial lifting, and is zero at indices not divisible by $f$. Summing the stated contributions over divisors gives exactly these valuations. An imprimitive prime must therefore be the largest prime of $d$. In this layer it is precisely $q$, once. Consequently $\operatorname{ord}_x(p)=d$ for every prime divisor $x$ of $C$.

The polynomial identity $\Phi_d(X)=\Phi_{\operatorname{rad}(d)}(X^{T_d})$ gives $F\equiv1\pmod{p^{T_d}}$. If the layer is not exceptional, write $b_x=v_p(S_x)>0$ for each $x\mid C$. Since $n_x$ is 3 or 5,

$$
 x^{15}\equiv1\pmod{p^{b_x}}.
$$

Moreover $S_x/p^{b_x}$ consists entirely of returning odd factors distinct from $p$. Their orders modulo $x$ divide $L_p$. Since $S_x\equiv1\pmod x$, raising to the power $L_p$ yields $d\mid b_x L_p$ and hence $b_x\ge d/g_p$. When $d>g_p\nu$, multiplication with all multiplicities gives $C^{15}\equiv1\pmod{p^{\nu+1}}$. Together with $F=qC\equiv1\pmod{p^{\nu+1}}$ this contradicts the definition of $\nu$. If $\nu=0$, even $b_x\ge1$ suffices without cleanliness. Empty products cause no exception to the proof.

## 2. A simultaneous count and finiteness consequence

For fixed $p$ each pair $(q,j)$ gives a different $d$, since $q$ and $j$ can be read from the largest prime of $d$ and its valuation. A prime in $C$ witnesses only one such $d$ by uniqueness of order. At most $s-1$ witnesses lie in $P$, at most $r+u$ are unsupported or lack a reverse, and at most $r+u$ are unclean low primes. Write $B=s-1+2(r+u)$. The result is

$$
 \sum_{q}\#\{j\le v_q(n_p):j\ge1,\ T_d>\nu,\ d>g_p\nu\}\le B ,
$$

where $q$ runs over the selected odd primes above. In an odd perfect number the total over **all** $p\in P$ is at most $s(s-1)+5r$. Indeed the $P$ witnesses cost at most $s(s-1)$, one-way arrows at most $r$, and an unclean low prime can be supplied by at most four rows because its column sums to at most four.

**A cheaper count when $p\nmid q^{15}-1$.** In these layers we never need the unclean category. Across all $p\in P$ in a hypothetical odd perfect number this gives

$$
\sum_{p\in P}\ \sum_{\substack{q\text{ odd prime}\\q\mid\gcd(n_p,S_p)\\p\nmid q^{15}-1}} v_q(n_p)
\le s(s-1)+r .
$$

For example, with $p=7$ and $9\mid n_p$, the prime 3 recurs in both $\Phi_3(7)=3\cdot19$ and $\Phi_9(7)=3\cdot37\cdot1063$. The residual primes 19 and 1063 cannot send back to 7 at either exponent two or four. Thus in an odd perfect number each has to be in $P$ or cost a one-way arrow. There is no bound on the number of layers in the test itself.

**Smooth-length corollary.** Suppose an odd perfect number has $s,r$ bounded and $g_p\le G$ for all $p\in P$. Assume every odd prime $q$ dividing each $n_p$ for $p\in P$ is at most $G$ and divides $S_p$. No upper bound on its powers is assumed. Put $V=15G$ and $J=\lfloor\log_2(GV)\rfloor$. Since $p\ge3$, we have $\nu<15\log_3 q\le V$. Any untested layer must have $q^{j-1}\le\nu$ or $q^j\le G\nu$, thus $j\le J$. Each high length has at most $G$ odd prime divisors and at most one copy of 2, the latter by $v_2(\sigma(m))=1$ for a perfect number. Therefore

$$
 \Omega(n_p)\le1+B+GJ,\qquad \tau(n_p)\le2^{1+B+GJ}.
$$

To state the consequence precisely, use the support estimate and the fixed-support size bound from [FM51, Theorem 1 and §5](https://github.com/jacobalansussman/mathslop/blob/364be42a83a93831dc5c118958e6d2b169f36111/papers/odd-perfect-numbers/12-Cancellation/Mixed-branching-2026-12-23-FM51.md) as draft inputs. At fixed $p\in P$ and $d\mid n_p$, the product of clean returning low bases of order $d$ divides $(p^d-1)/2$. The product of their divisor sums is at most twice the fourth power of that product since any subproduct of abundancies is at most two. Thus $\sum b_x<4d$, and each $b_x\ge d/g_p$. There are fewer than $4G$ such bases. Adding at most $r$ unclean low primes gives at most $r+4G\sum_{p\in P}\tau(n_p)$ low primes with a reciprocal neighbor in $P$. FM51 then bounds the support and hence the number of possibilities. The layer test itself is independent of FM51.

For instance $n_p=3^k$ at a regular $p\equiv1\pmod3$ has all its odd factors active. If all other high lengths are prime to 3 then $g_p=3$, so $\operatorname{rad}(n_p)>g_p$ fails for every $k$. If also $p\nmid 3^{15}-1$, then **every** one of the $k$ layers needs a distinct witness, giving $k\le s-1+r$ even without a hypothesis on the other lengths.

## 3. Boundary and checks

If $q$ divides the length but its order test fails, the factor $q$ that drives the contradiction is absent. If $\nu>0$ and other high lengths absorb the order, the second test can fail. The argument gives no absolute bound on $s$ or $r$. The smooth-length consequence uses other research drafts, and the test is an analyst-derived argument, separate from the automated search.

Run `python3 check.py` here. The program uses integer arithmetic to inspect small layers, checks the order, multiplicity and residue assertions, and exhibits an obstruction without assuming the existence of an odd perfect number.
