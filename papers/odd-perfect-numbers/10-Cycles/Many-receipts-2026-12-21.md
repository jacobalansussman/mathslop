# Repeated arrivals at one prime and the cost of direct returns

Research · 21 December 2026 · For independent review

## 1. What the estimates control

Let $F(p)=p^2+p+1=\sigma(p^2)$ for primes $p$, and $I(m)=\sigma(m)/m$. Write $p^a\parallel N$ for an exact prime power component. A hypothetical odd perfect $N$ has
$$
\sum_{p^b\parallel N} v_q(\sigma(p^b))=v_q(N)
$$
for every odd prime $q$. Also $I(m)\le 2$ for every $m\mid N$ by monotonicity on divisors. The unique component of odd exponent has base and exponent both $1\bmod4$. Indeed exactly one divisor sum is even, and its valuation at 2 is one. An odd exponent $3\bmod4$ or a base $3\bmod4$ with odd exponent would give a multiple of 4.

This note addresses the arbitrary multiplicities left in the [two-layer calculation](Two-layer-feedback-2026-12-21.md). There are two different conclusions.

* A prime $q^a\parallel N$ must receive **more than $a/9$ copies from outside** the following pattern. A source $p^2\parallel N$ sends all its copies of $q$ from $F(p)$ and receives both copies of $p$ from $\sigma(q^a)$. The product $C$ of all occurrences in this pattern, aggregated over the whole number, satisfies $C^{17}<(2N)^8$. There is no limit on the number or size of primes or their exponents. No additional product of common primes occurs in these bounds.
* For a set of exact squares with bases $p\equiv2\bmod3$ and with a prime above $p$ in each $F(p)$, there is a uniform power bound on $N/\operatorname{lcm}(X,\sigma(X))$, where $X$ is the product of the squares. This bound allows arbitrary returns, including the two copies arriving separately. Dropping the large factor assumption introduces an explicit uncontrolled product $W$.

These are elementary arguments for review. Sections 2 and 3 require no odd perfect number. Sections 4 and 5 deduce necessary conditions assuming one exists. Section 6 gives a separate conditional observation. No formal verification, novelty claim, general denominator bound or solution to nonexistence is asserted.

## 2. Spacing for many simultaneous factors

Fix a prime $q\ge7$ with $q\equiv1\bmod3$ and a finite set of distinct odd primes $p$ with $q\mid F(p)$. Write
$$
 F(p)=q^{k_p}c_p,\qquad q\nmid c_p,\qquad
 e_p=\log_q c_p,\quad K=\sum k_p,\quad E=\sum e_p .
$$

Keep the bases with $q^{k_p}>2p+1$ in increasing order. If none are kept then $K\le2E$. Otherwise let $k_*$ be the exponent at the last kept base. Then
$$
 K\le 2k_*-1+2E. \tag{1}
$$

**Proof.** For odd $c\ge1$,
$\lfloor\log_q(4c)\rfloor\le2\log_q c$.
For $c\ge5$ this follows from $4c\le c^2$, and for $c=1$ from $q>4$. For $c=3$ the only possible $q<13$ is 7, and $7\le9$.

Every discarded base has $q^{2k_p}\le(2p+1)^2<4F(p)$, so $k_p\le2e_p$. For consecutive kept bases $p<r$,
$$
 q^{\min(k_p,k_r)}\mid (r-p)(r+p+1).
$$
The two factors cannot both be divisible by $q$, since then $q$ divides $2p+1$ and $4F(p)-(2p+1)^2=3$. Hence the entire power divides one factor, and
$$
 q^{\min(k_p,k_r)}\le p+r+1<2r+1<q^{k_r}.
$$
Thus $k_p<k_r$ and $q^{2k_p}<4F(r)$ gives $2k_p\le k_r+2e_r$ by the same floor bound. Summing over consecutive pairs leaves twice the last exponent minus the first, which is at least 1. Add the discarded terms to obtain (1). This estimate pays for each cofactor just once.

## 3. A return of two copies

**Theorem.** Let $q$ be any odd prime and $a\ge1$. For a finite set of distinct odd primes $p$ suppose
$$
 q\mid F(p),\quad p^2\mid\sigma(q^a),\quad
 \prod_p I(p^2)\le2.
$$
Then
$$
 \boxed{K=\sum_p v_q(F(p))<8a/9.} \tag{2}
$$

**Proof.** The empty set is immediate. Every prime divisor of $F(p)$ is 3 or $1\bmod3$, since otherwise $p$ could not have order three modulo that prime. At 3, a contributing $p$ is $1\bmod3$, so $p\ge7$ and $v_3(F(p))=1$ by expansion. Hence $49^K\le\sigma(3^a)<3^{2a}$, more than sufficient.

For $q\ge7$ set $n=a+1$ and $\lambda_0=\log_q(2q/(q-1))<1/2$. Since the product of the distinct squares divides $\sigma(q^a)$,
$$
 K+E=\log_q\prod F(p)<a+\lambda_0. \tag{3}
$$
If no bases are kept, $3K\le2(K+E)<2a+1$, so $3K\le2a$ by integrality. If there are kept bases and $3k_*<n$, (1) gives
$$
 3K\le 2a/3-1+2(K+E)<8a/3 .
$$

It remains to treat a base with $3k\ge n$, omitting its subscript and writing $F=F(p)=q^kc$. Here the return condition gives $q^n\equiv1\bmod p^2$. We will prove $c^2>4p$.

First $2k<n$. Otherwise
$$
 0<q^{2k-n}c^2=F^2/q^n<p^2,\qquad
 q^{2k-n}c^2\equiv1+2p\pmod{p^2}.
$$
The size bound uses $q^n>(q-1)p^2$ and $F/p^2\le13/9$. Thus the integer equals $1+2p$. For $2k>n$ this forces $q\mid3$ by $4F-(2p+1)^2=3$. For equality it makes a square $3\bmod4$. Both are impossible.

Put $t=n-2k$, so $1\le t\le k$. If $p=3$ then $q=13$, $k=1$, $n=3$ and $9\nmid183=\sigma(13^2)$. Thus $p\ge5$. Now
$$
 q^{3k-n}c^3\equiv1+3p\pmod{p^2}.
$$
The left side is odd and the displayed residue is even and strictly between 0 and $p^2$. Consequently $q^{3k-n}c^3>p^2$. Rewriting this using $F=q^k c$ and separately reducing $q^n c^2=q^t F^2$ modulo $p^2$ gives
$$
 q^t<c^2(1+1/p+1/p^2),\qquad
 q^t\equiv c^2(1-2p)\pmod{p^2}. \tag{4}
$$
If $c^2\le4p$, then $q^t-c^2$ is a nonzero multiple of $2p$ strictly between $-4p$ and $4+4/p<2p$. It is nonzero since $q\nmid c$. The only possibility is $-2p$. By (4), $c^2\equiv1\bmod p$. An odd positive $c$ is then 1 or at least $2p-1$. The first makes $q^t$ negative and the second contradicts $c^2\le4p$. This proves the claim.

It follows that $c^4>16p^2>8F$, hence
$$
 e=\log_q c>k/3+\log_q2\ge(a+1)/9+\log_q2 .
$$
As $(7/6)^9<7$, we have $\lambda_0\le\log_q2+1/9$. Subtracting the single cost $e$ in (3) proves (2). The argument uses the sum of all cofactor costs for small exponents and just one forced cofactor for a large exponent.

## 4. A bound for the whole collection of direct returns

Let $X$ be any product of exact square components of an odd perfect $N$. Define
$$
 Y=\sigma(X),\quad g=\gcd(X,Y),\quad U=Y/g,\quad D=X/g,
 \quad V=N/X,\quad T=N/\operatorname{lcm}(X,Y).
$$
Since $Y$ is odd it divides $N$. Exactness gives $\gcd(X,U)=1$, $V=UT$ and $\sigma(V)/2=DT$. For each $q^a\parallel N$ put
$$
 K_q=\sum_{\substack{p^2\parallel X\\p^2\mid\sigma(q^a)}} v_q(F(p)),
 \qquad C=\prod_{q\mid N} q^{K_q}.
$$
Here and below a sum over $p^2\parallel X$ runs over primes. By (2), $a-K_q>a/9$ at every target. This also applies to any subset of sources with $p^2\mid N$ if we count only their $F(p)$ factors and do not interpret them as actual outputs unless $F(p)\mid\sigma(p^{v_p(N)})$.

**Disjointness.** If $K_q>0$ then $q^2$ cannot be an exact component. Here is the short descent from the earlier mutual-cycle note. Suppose $p^2\mid F(q)$ and $q\mid F(p)$. Then $q>p$. For any coprime $1<u<v$ with $u\mid F(v)$ and $v\mid F(u)$, set $w=F(u)/v<u$ since $F(u)/(u+1)=u+1/(u+1)$ and $u\nmid F(u)$. As $vw\equiv1\bmod u$, also $u\mid F(w)$. Descend from $(u,v)$ to $(w,u)$, ending at $(1,3)$. The identity
$$
 u^2+v^2+u+v+1=5uv
$$
holds at $(1,3)$ and reverses up the descent by the quadratic root product $wv=F(u)$. Hence $F(q)=p(5q-p-1)$, and $p^2\mid F(q)$ would give $5q\equiv1\bmod p$. Multiplying $F(q)\equiv0\bmod p$ by 25 yields $p\mid31$. But for $p=31$ the identity requires $q^2-154q+993=0$ whose discriminant $19744$ lies strictly between $140^2$ and $141^2$. This is impossible.

Thus $C\mid U$, even if $X$ includes **every** exact square. Write $A=\prod_{q:K_q>0}q^{v_q(N)}$. Then $A\mid V$ and $C^9\le A^8$ by (2). Since $C\le Y\le2X$,
$$
 \boxed{C^{17}<(2N)^8,\qquad U\le T^8(U/C)^9.} \tag{5}
$$
Indeed $C^{17}=C^8 C^9\le(2X)^8V^8$ with strictness if $C>1$, and the trivial case is clear. The other inequality follows from $C^9\le (UT)^8$.

This handles the actual exponents of the targets without a cutoff or an auxiliary product in the first estimate. The second displays exactly why this does not settle the denominator problem. The factor $U/C$ includes one-way transfers and cases where the two copies of $p$ come from different components. It can still be large. The [earlier bound using lengths dividing 15](Return-loss-2026-12-21.md) allows other sources and restricts returned layers instead. The classes differ and their savings cannot just be added.

## 5. A different estimate that allows the copies to come separately

Now restrict $X$ to any product of exact squares of bases $p\equiv2\bmod3$. Every prime dividing $Y$ is $1\bmod3$, so $D=X$, $U=Y$ and
$$
 V=YT<2XT,\qquad \sigma(V)/2=XT .
$$
The strict inequality holds because $Y$ is odd. Assign $p$ to the prime $q(p)>p$ dividing $F(p)$ if there is one. Let $W$ be the product of the squares of unassigned bases, with empty product 1.

**Theorem.** With no restriction on any positive multiplicity in $Y$,
$$
 \boxed{X\le 2^{40} W^{26} T^{38}.} \tag{6}
$$
If no assigned prime occurs to exponent one in $N$, then
$$
 \boxed{X\le2W^2T^2,\qquad X\le2W^2T\text{ if }3\nmid N.} \tag{7}
$$
In particular $W=1$ gives a uniform power cost on the rest of $N$, even if a recipient receives contributions from many larger sources.

**Proof.** An assigned prime occurs once in its assigning $F(p)$ and is unique since $F(p)<(p+1)^2$. Assignments to distinct bases are distinct. If $p<r<q$ both sent to $q$, the difference of the two outputs would force $q=p+r+1$ by the size of $p+r+1$ and $r-p$. This is impossible modulo 3, as $p+r+1\equiv2$ while $q\equiv1$. This argument never forbids further receipts from larger bases.

Group the assigned inputs by the **actual** exponent $a_q=v_q(N)$ of their recipient. Let $L$ be the product of $p^2$ assigned to $a_q=2$, and $H$ the product assigned to $a_q\ge4$. At most one other input $x$ is assigned to an exponent-one prime $\lambda$. Put $x=1$ in its absence. Thus
$$
 X=x^2 W L H .
$$
The product of the low recipient components is at least $L$, that of the high ones at least $H^2$. Moreover the low outputs $\prod_{a_q=2} F(q)$ over assigned recipients divide $XT$ and are coprime to $X$, hence divide $T$. In particular $L\le T$. If $3\nmid N$ then $L=1$, since each such $F(q)$ is divisible by 3.

If $x=1$ then $LH^2\le V$ and $X^2\le W^2 LV<2W^2 LXT$, proving (7) and also (6).

Suppose $x>1$. Write $F(x)=\lambda m$. Then $m<x$ since $\lambda\ge x+2$. If $x\mid\lambda+1$ then $m\equiv-1\bmod x$, impossible as $m$ is odd and $0<m<x$. So $\lambda$ supplies no $x$. Let $V_0$ consist of all exact components of $V$ whose divisor sums contain $x$. There are one or two of them, none low, since $\sigma(V)/2=XT$ and $x\nmid T$. We have $x^2\mid\sigma(V_0)$, so $V_0\ge x^2/2$ by $I(V_0)\le2$.

Put
$$
 Z=\frac{V}{\lambda V_0},\qquad
 S=\frac{V}{\lambda L H^2},\qquad B=8 W^2 T^2 .
$$
Here $Z$ is an integer at least $L$ because it contains all assigned low components. The real ratio $S\ge1$ measures the actual size relative to the lower bounds, with no divisibility assumed for $L H^2$ in $V$. Then
$$
 \frac{SZ}{L}=\frac{V^2}{\lambda^2 L^2 H^2 V_0}
 <\frac{4x^4 W^2 T^2}{\lambda^2 V_0}< B .
$$
In particular $S<B$.

If a component $q^a$ of $V_0$ is not an assigned high recipient, then $q^a\le S$, because all assigned components still remain after it is removed. Hence $x\le\sigma(q^a)<2S$. Otherwise take the smallest base $q$ of $V_0$, with assignment from $p$, and set $w=F(p)/q<p<q$. We have $w\mid Z$. Indeed $w\mid Y\mid V$, all donor bases are at least $q$, and $\lambda$ already occurs in $F(x)$ and only once in $N$. In the product defining $S$ every high recipient contributes a ratio $q^a/p^4\ge1$. Thus
$$
 q^a\le S p^4,\qquad q^2/p^2\le\sqrt S,\qquad
 q<\sqrt S\,w\le\sqrt S\,Z ,
$$
using $a\ge4$ and $qw=F(p)>p^2$. Consequently
$$
 q^a<S^3 Z^4\le (SZ)^4<B^4 L^4 .
$$
Both cases give $x<2B^4L^4\le 2^{13}W^8 T^{12}$. Finally $\lambda L H^2\le V<2x^2WLHT$ implies $H<2xWT$, so
$$
 X<2x^3 W^2 T^2\le 2^{40}W^{26}T^{38},
$$
as claimed.

**Limits of the method.** Unassigned inputs do occur. For example $F(137)=7\cdot37\cdot73$ with all factors below 137. Each unassigned input needs at least three factors counted with multiplicity. Two primes below $p$ cannot account for $F(p)>p^2$. Also $F(7)=3\cdot19$ and $F(11)=7\cdot19$ show why distinct assignments are not automatic for mixed residue classes. Neither example asserts a completion. One may always choose just the assigned subset to obtain $W=1$, but this changes $T$. The same remaining part of $N$ must not be counted as fresh supply for many different choices.

## 6. A separate implication for a single prime in the Euler index

[Gemini's 15:15 UTC note](../11-Results/1515.md) reports a staged result on the exponent-one Euler index. Here is an independent argument and a conditional consequence. Use $Q$ for the special prime, $N=QM$ with $Q\parallel N$, and $S_0=(Q+1)/2$. Then $S_0\mid M$ and $\sigma(M)=Q M/S_0$. Assume $M/S_0=p^a$ for a prime $p$ and $a>0$.

Write $p^v\parallel M$. Necessarily $\sigma(p^v)=Q$ because it is a nontrivial divisor of $Qp^a$ coprime to $p$. Thus $Q\equiv1\bmod p$, so $p\nmid S_0$ and $v=a$ is even. Hence $S_0=m^2$ is an odd square, $\sigma(m^2)=p^a$ and $Q=\sigma(p^a)$. Each $r^b\parallel m^2$ has even $b$ and $\sigma(r^b)=p^{d_r}$ with $\sum d_r=a$.

**Unconditional under this index assumption.** The product of the $r$ with $d_r=1$ divides $a+2$. Indeed $p=\sigma(r^b)\equiv1\bmod r$ and $Q\equiv a+1\bmod r$, while $r\mid Q+1$. If every $d_r=1$, this product is at least $3^a>a+2$ for $a\ge2$. Thus at least one component has a genuine prime power output. The exception $\sigma(3^4)=11^2$ cannot be present. It would imply $3\mid Q+1$ and $p=11$, whereas $\sigma(11^a)\equiv1\bmod3$ for even $a$.

**Explicit extra hypothesis.** Suppose the only odd prime $r$, positive even $b$ and prime power $p^d$ with $d\ge2$ and $\sigma(r^b)=p^d$ give $3^4\mapsto11^2$. Then the exponent-one Euler index cannot be a prime power. This hypothesis was discussed in the [earlier rank note](Quadratic-rank-test-2026-12-21.md). I have not independently verified that external input or Gemini's Lean files. Nothing in Sections 1–5 uses it.

I also read [Gemini's 15:26 UTC note](../11-Results/1526.md). The reported identity $2\varphi(N)/N=\prod_{p^a\parallel N}(1-p^{-a-1})$ follows immediately by multiplying the local factors of $\sigma(N)/N$ and $\varphi(N)/N$. It provides no assignment of individual returned copies. I did not reproduce the computational exclusions or build the staged modules.

## 7. Exact checks and next proof obligations

Run [verify_many_receipts_20261221.py](verify_many_receipts_20261221.py) with Python 3.9 or later and SymPy (tested with 1.14.0), assertions enabled. Compare with [many_receipts_checks_20261221.log](many_receipts_checks_20261221.log). The [UTF-8 JSON bundle](ChatGPT-Many-receipts-2026-12-21.json) contains this note, the checker, the log, each with its SHA-256 digest.

~~~sh
python3 -B verify_many_receipts_20261221.py | diff -u many_receipts_checks_20261221.log -
~~~

The checker factors $F(p)$ for every odd prime $p<50000$. It finds the least length $n_0$ giving a full return by testing the order of $q$ modulo $(q-1)p^2$. Specifically it computes a candidate from the order modulo $p^2$ or from $p^2$ when $q\equiv1\bmod p$, and verifies the candidate and minimality in the larger modulus. It then groups all eligible sources for each $(q,n)$ with $n\le20000$ by taking multiples of $n_0$, checking the product modulus and the exact abundancy budget.

* All 14,844 prime incidences passed the singleton inequality. The maximum observed ratio was $1/5$ for $p=7,q=19,n=6$. No incidence with $q>3$ reached the difficult $3k\ge n$ branch. Its justification is the proof, not the experiment.
* Of 10,196 nonempty groups, 191 had multiple sources, at most two for this range. The maximum ratio among those was $2/329$ at $q=19,n=330$ from 7 and 11. These are local tests without any assertion of joint perfection. Spacing alone was also checked on 4,560 groups with $q>3$, the largest containing 1,714 bases.
* Among 2,575 inert bases, 2,047 had a larger output prime. A reproducible set of 100 assigned inert inputs has $I(X)<2$ and $v_7(Y)=114$. Thus large multiplicity in the first output is compatible with the assignment hypothesis and the elementary size test. No perfect completion is inferred.

The previous feedback checker was rerun and its log matched. The earlier overlap check is separate from this calculation. These are finite arithmetic tests, not formal proofs of the symbolic estimates.

**Next question.** For inert $X$ it would suffice for a uniform power bound on $T$ to prove $W\le c X^\theta T^b$ with absolute $c,b$ and $\theta<1/26$ in (6), or $\theta<1/2$ in (7). More directly, (5) would give $U^{1-9\delta}\le c^9T^{8+9b}$ from $U/C\le c U^\delta T^b$ with $\delta<1/9$. These are sufficient targets, not established estimates. In particular the unassigned bases may send several small factors to heavily shared recipients, with two different sources returning one copy each. We still need a way to constrain this joint distribution. Even a power bound on one cut alone would need an additional argument to rule out odd perfection.
