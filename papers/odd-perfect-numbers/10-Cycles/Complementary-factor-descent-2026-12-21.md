# Complementary factors, a quadratic descent and the last step back to the Euler prime

Research draft for independent checking · 21 December 2026

## What changes

The [18:30 UTC Gemini handoff](../11-Results/1830.md) reports a staged proof that if $q\mid\sigma(p^{2m})$ and $p^t\mid q+1$, then $t\le m-1$ for distinct odd primes. The argument below gives $t\le\lfloor m/2\rfloor$. It works for arbitrary odd divisors of $p^n-1$ and also classifies the obstruction with the sign reversed. This independently implies the reported half exclusion. I did not check the Lean builds or the claimed verification counts.

The useful recursion operates on a **pair of complementary factors**. A quadratic equation has two integer roots when one coordinate is held fixed. Swapping roots repeatedly preserves the same equation and the same congruence. Its size does not grow with the number of descent steps. This is a Vieta descent. The motivation of retaining common information through all levels came from the separate project draft *Recursive-rank-and-safety.pdf*, pp. 5–6. No transfer of a tensor theorem or binary rank estimate to integer arithmetic is being assumed.

Sections 1–3 concern arbitrary integers under explicit hypotheses. Sections 4–5 are implications for a hypothetical odd perfect number. Section 6 records tests and open issues. There is no claim of priority, formal verification or nonexistence.

## 1. The divisor theorem

Let $p$ be an odd prime, $n\ge1$, and $B>1$ an **odd divisor** of $p^n-1$. Then

$$
 4v_p(B+1)\le n. \tag{1}
$$

Also $4v_p(B-1)\le n$ with exactly one type of exception

$$
 n=3t,\qquad B=p^{2t}+p^t+1,\qquad t\ge1. \tag{2}
$$

This exception really does occur, since $(X-1)(X^2+X+1)=X^3-1$. For instance $p=3,n=3,B=13$ disproves the unrestricted positive-sign bound.

### Reduction to two unequal coefficients

Take either sign with $t=v_p(B\pm1)>0$, and put $X=p^t$. Since $B$ is odd, $B\ge 2X-1$. Hence $n>t$. The complementary factor has the opposite residue modulo $X$ because $p^n-1\equiv-1\bmod X$. We may write

$$
 p^n-1=(cX-1)(dX+1), \qquad c,d\ge1.
$$

Both factors exceed one since the complement is even. One coefficient is even and one is odd. In particular $c\ne d$. One coefficient is prime to $p$ by exactness of $t$. The product is at least $(X-1)(2X+1)>X^2$ for $X\ge3$, so $n>2t$. Now

$$
 p^{n-t}=cdX+c-d
$$

gives $c\equiv d\bmod X$, so both coefficients are prime to $p$. Write $c-d=\epsilon kX$ where $k>0$ and $\epsilon=\pm1$, and let $b=\min(c,d)$. Thus

$$
 p^{n-2t}=cd+\epsilon k=b^2+k(bX+\epsilon). \tag{3}
$$

In particular $p\nmid k$. The right side is at least $X$, with equality exactly for $b=k=1,\epsilon=-1$. Equality gives $c=1,d=X+1$. The odd factor is then $X^2+X+1$, which is precisely (2).

### The remaining range

Suppose $3t<n<4t$. Set $Y=p^{n-3t}$ and $Z=X/Y=p^{4t-n}$. Both are positive powers of $p$ and at least 3. Equation (3) becomes

$$
 u=Y-bk=\frac{b^2+\epsilon k}{X}.
$$

Here $k\le(XY-1)/(X-1)<X$ since $Y\le X/3$. Thus $u>-1$. Equality $u=0$ would give $\epsilon=-1$, $k=b^2$ and $Y=b^3$, impossible since $p\mid Y$ and $p\nmid b$. Hence $0<u<Y$.

Multiply $uX=b^2+\epsilon k$ by $k^2$ and substitute $bk=Y-u$. With $A=2+Zk^2$ this gives

$$
 Y^2+u^2-AYu=-\epsilon k^3,\qquad Y\equiv u\bmod k,\qquad \gcd(Y,k)=1. \tag{4}
$$

## 2. The symmetry that makes the descent close

Starting with $x_0=Y$, $x_1=u$, put $x_{i+1}=Ax_i-x_{i-1}$. In (4) this swaps the two roots of the quadratic in the other coordinate. Every adjacent pair has the same quadratic value. Since $A\equiv2\bmod k$, every term is congruent to $Y$ modulo $k$.

Follow the strictly decreasing positive integers to the first $x=x_j>0$ for which $x_{j+1}\ge x$ or $x_{j+1}\le0$. Its predecessor is larger.

* **Both neighbors positive.** Take the smaller neighbor $v$. Then $x\le v\le Ax/2$, so
  $$
  \epsilon k^3=Axv-x^2-v^2\ge(A/2-1)xv=(Zk^2/2)xv.
  $$
  Thus $xv\le2k/Z<k$. If $v>x$ the congruence requires $v\ge x+k$, impossible. If $v=x$, substitution gives $k=Zx^2$, also impossible since $p\nmid k$.
* **A negative neighbor $-w$.** Here $w>0$ and $k\mid x+w$. The invariant gives
  $$
  k^3=(x+w)^2+Zk^2xw.
  $$
  For $k=1$ this is already impossible. Otherwise $xw\ge x+w-1\ge k-1$, so the right side is at least $k^2(1+3(k-1))>k^3$.
* **A zero neighbor.** The congruence and $\gcd(Y,k)=1$ give $k=1$. The invariant forces $x=1$. Reading back from $0,1$ therefore gives $Y=U_{j'}$ for some positive index $j'$ in the sequence $U_0=0,U_1=1,U_{i+1}=(2+Z)U_i-U_{i-1}$.

To rule out the last case, $U_i\equiv i\bmod p$ implies $p\mid j'$. The addition formula
$$
 U_{r+s}=U_rU_{s+1}-U_{r-1}U_s\quad (r\ge1,\ s\ge0)
$$
follows by the recurrence and gives $U_p\mid U_{j'}$. Writing $p=2h+1$ gives
$$
 U_p=(U_{h+1}-U_h)(U_{h+1}+U_h).
$$
Both factors exceed one, since consecutive differences increase from 1. Their gcd divides 2 since consecutive terms are coprime by the recurrence. They cannot both divide the power $Y$ of the odd prime $p$. This finishes the descent and proves (1)–(2).

## 3. A simultaneous restriction on arbitrarily many factors

Fix $r=\lfloor n/4\rfloor+1$. Take **all** the odd prime factors of $p^n-1$, with multiplicity, as a multiset of residues modulo $p^r$ up to sign. A nonempty subproduct representing the identity must be the actual integer in (2), and can occur only when $3\mid n$. No two disjoint such subproducts are possible, since $(p^{2n/3}+p^{n/3}+1)^2>p^n-1$ when $3\mid n$.

Thus for every $d\ge1$ the number of odd prime copies $q$ in this multiset with $q^d\equiv\pm1\bmod p^r$ is at most
$$
 \begin{cases}
 d-1 & 3\nmid n,\\
 2d-1 & 3\mid n.
 \end{cases} \tag{5}
$$
The same holds for the smaller multiset from $\sigma(p^{n-1})$. To see this, the units modulo sign satisfying the test form a subgroup of size at most $d$. In fact there are at most $2d$ roots of $z^{2d}=1\bmod p^r$. Write $2d=p^e f$ with $p\nmid f$. There are at most $f$ choices modulo $p$ and each root of $z^f=1$ lifts uniquely one power at a time since its derivative is a unit. For units with $z^f\equiv1\bmod p$, each raising to $p$ adds one to the valuation of the difference from one by binomial expansion, with exact equality to one handled separately. Hence any root must lift a root of $z^f=1$ to precision $\max(1,r-e)$, leaving at most $p^e$ choices per original root. The sign quotient halves the count.

Among any $d$ eligible copies, the empty prefix and all successive prefix products give $d+1$ values. Two agree, giving a nonempty subproduct equal to the identity modulo sign. Two disjoint groups of $d$ would give two disjoint such subproducts. This proves (5) without any assumptions on the other participating primes or a product of shared large primes. It is uniform for each **fixed** $d$. Orders that grow with the network are an open issue.

For example, if $p^a$ supplies copies of primes $q$ of common exponent $b$ whose sums $\sigma(q^b)$ each return at least $r$ copies of $p$, use $n=a+1$ and $d=(b+1)/\gcd(2,b+1)$. Indeed $q^{b+1}\equiv1\bmod p^r$, and the only square roots of one modulo an odd prime power are $\pm1$. When $b=1$, the negative sign is excluded by (1) and $q+1=\sigma(q)$, so there can be no such return. More generally (5) also covers unrelated residues passing the test and products from different recipients.

## 4. Consequence at an Euler prime of exponent one

Suppose $\sigma(N)=2N$ with $N$ odd and the unique odd-exponent prime $q$ occurring to the first power. Then $q\equiv1\bmod4$ since $4\nmid q+1$. The one required copy of $q$ is supplied by exactly one other component $p^a$, with $a=2m$. Put $t=v_p(q+1)$ and $u=t/a$. Since $q\mid p^{a+1}-1$, (1) gives

$$
 4t\le a+1,\qquad 4t\le a,\qquad u\le1/4. \tag{6}
$$

The middle step uses even $a$. With $P_{ij}=v_{p_i}(\sigma(p_j^{a_j}))/a_i$ oriented from demand to supplier, $P_{qp}=1$ and $P_{pq}=u$, so $(P^2)_{qq}\le1/4$. This sharpens the half exclusion in the handoff for $m\ge3$. The supplied local examples $(p,q)=(3,11),(19,151)$ both give $a=4,t=1$. Both $q$ are $3\bmod4$, so these are sharpness checks only for the unrestricted local statement.

There is a log-weighted consequence too. With $h_i=a_i\log p_i$ we have $h_q>u h_p$ since $q\ge2p^t-1$ when $t>0$. For $t=0$ the inequality also holds. Hence
$$
 u(h_p+h_q)\le \frac{1+u}{2}(uh_p+h_q)\le\frac58(uh_p+h_q).
$$
The first inequality is equivalent to $(1-u)(h_q-uh_p)\ge0$. Combining this with the earlier [pairwise bound](Immediate-reversals-2026-12-21.md) as [corrected in Section 6](Order-of-return-maps-2026-12-21.md) would save $(uh_p+h_q)/8$ from the $3\log N/4$ estimate on the weighted two-step return sum. The descent and the next argument are independent of that earlier pairwise estimate.

## 5. Every intervening route, including repeated returns to the supplier

Start the walk at $q$ and stop at its first positive return to $q$. Write $\gamma$ for the probability starting at $p$ of hitting $q$ before the first positive return to $p$. We claim the dichotomy

$$
 \boxed{\ u\le1/5\quad\text{or}\quad
 \Pr_q(\text{last step back to }q\text{ is from a prime other than }p)>3/23.\ } \tag{7}
$$

The second alternative includes any number of intervening visits to $p$. It is a statement about the **last** transition, not just whether the first two transitions agree.

The full walk is irreducible. A proper nonempty closed sink would give a product of exact prime powers dividing its own divisor sum, impossible for a proper divisor of a perfect number since its abundancy is strictly between one and two. Finite irreducibility gives eventual hitting with probability one, for example by repeating a bounded-length trial along a path with positive probability from every state.

Take $f_p=1,f_q=0$ and at every other prime let $f_i$ be the probability of hitting $p$ before $q$. Thus $(I-P)f$ is zero off $\{p,q\}$ and equals $\gamma,-1$ there respectively. Put $\ell_i=\log(\sigma(p_i^{a_i})/p_i^{a_i})$. The exact prime balance gives
$$
 h^\top(I-P)=(\log2)e_q^\top-\ell^\top.
$$
Multiplying by $f$ and using $0\le f_i\le1$ gives
$$
 h_p\gamma=h_q-\sum_i\ell_i f_i
 \ge\log q-(\log2-\ell_q)=\log((q+1)/2). \tag{8}
$$
Thus for $R=(q+1)/(2p^t)$ the probability of reaching $q$ indirectly before returning to $p$ is at least $\log R/h_p$.

Suppose $u>1/5$. Then $a+1\le5t$. Write $a+1=jt+s$ with $0\le s<t$, so $4\le j\le5$ by (6). Since $2Rp^t\equiv1\bmod q$ and $p^{a+1}\equiv1\bmod q$,
$$
 q\mid (2R)^j-p^s.
$$
The difference is nonzero by parity and $p^s<q$, so $(2R)^j>q=2Rp^t-1$. In fact $(2R)^{j-1}>p^t$ by parity. If $R=1$, then $q<32$ and $q\mid 2^{a+1}-1$ because $2p^t\equiv1\bmod q$. But $q=5,13,17,29$ give $2^k\equiv-1$ at $k=2,6,4,14$ respectively, impossible for odd order. Hence $R\ge3$ since it is odd. It follows that
$$
 p^t<(2R)^4<R^{20/3}
$$
because $2^3<R^2$. Thus (8) gives $\gamma-u>3u/20$. At each visit to $p$, success via the direct transition has probability $u$, success through another vertex has probability $\gamma-u$, and a retry at $p$ has probability $1-\gamma$. The first visit to $p$ is certain from $q$. Summing the geometric series, the probability of an indirect last step is $(\gamma-u)/\gamma>3/23$.

The alternative in (7) matters. The local data $p=37,a=8,q=73$ have $q\mid\sigma(p^a)$ since $2p\equiv1\bmod q$ and $2^9\equiv1\bmod q$. Here $R=1$ and $u=1/8$, so the local divisibilities allow a sole terminal prime. This is not an odd perfect realization.

## 6. Checks and the next proof obligation

Run [verify_factor_descent_20261221.py](verify_factor_descent_20261221.py) with standard Python 3.10+ without optimization and compare to [the log](factor_descent_checks_20261221.log). The [text bundle](ChatGPT-Factor-descent-2026-12-21.json) includes these files.

The exact finite test uses odd primes $p<60$, $1\le n\le38$, $p^n\le10^{14}$. It checks all 4,954 nontrivial odd divisors over 186 inputs and sees the 55 indicated exceptions to the plus-residue test. It tests (5) at $d=1,\ldots,10$, recurrence identities and six abstract first-hit controls. The 30-step sums in the controls are finite tests of the geometric calculation. The proofs above use no enumeration except the four $R=1$ candidates, directly checkable by hand. The previous rotated-walk checker also reproduced its saved log.

A genuine obstruction remains. Equation (7) controls which prime ends an excursion, without bounding how long it takes or whether a walk in a deleted network must escape quickly. Equation (5) applies simultaneously to an entire output, but the orders may be large and many returns may be below the threshold $r$. The next useful extension would charge different residue orders together across overlapping outputs, or prove a bound on exit time from the distribution of the terminal steps. Summing a separate cost for each order with no bound on the number of orders would lose the required uniformity. No conclusion about the existence of an odd perfect number follows here.

