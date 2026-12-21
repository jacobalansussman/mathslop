# Immediate reversals and cycles of arbitrary length

Research draft · 21 December 2026 · For independent checking

The [previous exterior recursion](Recursive-exterior-2026-12-21.md) left a gap between the cost of reproducing an entire relation and the existence of one integer realizing one entry. Here we work with a single actual assignment. We eliminate repeated two-way transfers exactly and give a separate bound for a specified cycle of any length. Both arguments are elementary. Neither requires an arithmetic tensor geometry theorem. No general nonexistence claim, formal verification or claim of priority is made.

## 1. Setting

For an odd integer $m=\prod x_i$ with $x_i=p_i^{a_i}$ its exact components, allocate copies $e_{ji}$ of $p_i$ supplied by $\sigma(x_j)$ up to its demand $a_i$. Fill as many slots as possible at each prime, with arbitrary tie breaking. Define

$$
 P_{ij}=e_{ji}/a_i,\quad c_j=\sigma(x_j)/\prod_i p_i^{e_{ji}},\quad
 U=\prod c_j,\quad D=m/\gcd(m,\sigma(m)).
$$

Thus $I(m)=\sigma(m)/m=U/D$ in lowest terms. The backward walk chooses a fresh uniform slot of its current prime each time and stops at an unfilled one. It has matrix $P$ with zero diagonal. No independence assumption about arithmetic is made. For a hypothetical odd perfect number all rows sum to 1, and every odd prime in any output is fully accounted for. Every proper nonempty subproduct is deficient by multiplicativity. Also $4\nmid\sigma(m)$ for any such subproduct or the full integer.

## 2. A cycle estimate independent of length

Take distinct components in a simple directed cycle of length $k\ge2$. Assume the product of these components is deficient. With indices cyclic, write

$$
 p_i^{t_i}\mid\sigma(x_{i+1}),\qquad 1\le t_i\le a_i,\quad
 d_i=p_i^{a_i-t_i},\quad b_{i+1}=\sigma(x_{i+1})/p_i^{t_i}.
$$

Use $t_i=e_{i+1,i}$ for walk probabilities. Put $B=\prod d_i$, $C=\prod b_i$, $R=\prod p_i$, $L=\prod(p_i-1)$, $Z=R/L$, $X=\max x_i$ and $\lambda=\prod(t_i/a_i)$. Here $B$ counts what is left **on this cycle**. It need not equal the reduced denominator $D$. Let $R_f$ be the product of bases on links with $t_i=a_i$.

**Proposition.** Without restrictions on parity of exponents,

$$
 X<RB^2\le R_f B^3.
 \tag{1}
$$

If every link is partial, or if $Z\ge2$, then $X<B^3$ and

$$
 \boxed{\lambda<\exp(-1/3).}
 \tag{2}
$$

More generally $\lambda<\exp(-(1-\eta)/3)$ whenever $\log R_f\le\eta\log X$, $0\le\eta<1$. A sufficient condition is $\sum_{t_i=a_i}1/a_i\le\eta$. These are dimension-free bounds on a single route.

**Proof.** We have $1<C/B<2$, so the odd integer $B$ is at least 3. Write $\Delta=RB-LC>0$ using the strict geometric series bound. Start at a component of size $X$ and iterate once around the cycle using

$$
 x_{i+1}=(1-1/p_{i+1})(b_{i+1}/d_i)x_i+1/p_{i+1}.
$$

The final linear coefficient is $LC/(RB)$. In each constant term the product of later $b$'s divided by later $d$'s is at most $C$. The remaining terms telescope because each is $1/p_j$ times the product of all later $(1-1/p_h)$. Therefore

$$
 \Delta X\le BC(R-L). \tag{3}
$$

If $Z<2$, then $C(R-L)<BR$ since $C<2B$ and $R-L<R/2$. Use $\Delta\ge1$. If $Z\ge2$, then $\Delta\ge R(B-C/2)\ge R/2$. Also

$$
 I(\prod x_i)/Z=\prod(1-1/(p_i x_i))
 \ge1-\sum_i p_i^{-2}>3/4,
$$

since the odd-prime sum is bounded using
$\sum_{n\ge1}(2n+1)^{-2}<\sum_{n\ge1}1/(4n(n+1))=1/4$.
Thus $Z<8/3$, so $X\le 2BC(1-1/Z)<(5/2)B^2<B^3$ and also $X<RB^2$ as $R\ge15$. Each partial base divides $B$, proving (1). Finally

$$
 -\log\lambda\ge\sum_i(1-t_i/a_i)\ge\log B/\log X .
$$

This proves all claims. For a specified route satisfying (2), the chance of following it for $n$ consecutive laps from its start is below $e^{-n/3}$ for $n\ge1$. Its expected number of complete initial laps is below $1/(e^{1/3}-1)$.

**Scope.** Every simple cycle in a deficient block qualifies for (1). In a full hypothetical perfect number this proof only applies to proper cycles. For $Z<2$ the factor $R_f$ remains uncontrolled. Even in the all-partial case, (2) does not sum probabilities over different routes. A graph-theoretic warning is a walk on three vertices with equal probabilities to the two others. Every simple cycle has weight at most $1/4$, yet the walk never stops. This is an abstract matrix, not a divisor-sum example.

## 3. Two-way transfers, including full slots

Let $p,q$ be distinct odd primes, $x=p^a$, $y=q^b$ and $4\nmid\sigma(xy)$. Set
$$
 t=\min(a,v_p(\sigma(y))),\quad j=\min(b,v_q(\sigma(x))),\quad
 u=t/a,\quad v=j/b,\quad T=p^t,\quad Q=q^j,\quad H=\log x,\quad K=\log y.
$$

**Theorem.** Uniformly in both bases and exponents,

$$
 \boxed{\max(u,v)+4uv\le3,\qquad
 4uv(H+K)\le3(uH+vK).} \tag{4}
$$

These bounds persist when either allocated fraction decreases. For the second, divide by $uv$ when both are positive.

### A two-prime inequality used below

For $0<t<a$ and $0<j<b$ we use $(TQ)^3<pq(xy)^2$ from the 19 December project note *Odd-perfect-prime-overlap.pdf*, pp. 2–3. Here is the required case with its proof. Relabel temporarily so $p<q$. Put $A=x/T$, $B'=y/Q$, $J=AB'$, $c=\sigma(x)/Q$, $d=\sigma(y)/T$. Then $J<cd<pqJ/((p-1)(q-1))<2J$ and $\delta=pqJ-(p-1)(q-1)cd$ is positive odd. Solving the geometric series equations gives
$$
 \delta T=qB'+(p-1)c,\qquad \delta Q=pA+(q-1)d,\qquad q-1\mid pA-\delta .
$$
Multiply the identities and use the upper bound on $cd$ also on cross terms, substituting $d=cd/c$ or $c=cd/d$. This gives
$$
 \delta^2 F<2/J+q/((p-1)Ac)+p/((q-1)B'd),\qquad F=TQ/(pqJ^2).
$$
If $\delta\ge3$ and $\delta\ne pA$, divisibility gives $q\le\max(pA,\delta)$. Thus the middle term is at most $\delta/2$ and the last is at most 1, so $F<1$. If $\delta=pA$, then $d=pA(Q-1)/(q-1)\ge pAQ/q$, hence $cQ<2qB'/p$. As $Q,B'$ are powers of $q$, $Q\le B'$. Now $x<cQ$ gives $F<2Q/(p^2A^3B')<1$. If $\delta=1$, $q\le(pA+1)/2$ since $pA\ne q$. Set $\alpha=(p+1/A)/(2(p-1))\le5/6$, $\beta=p/((q-1)B')\le1/5$. As $\alpha\ge\beta$, $\alpha/c+\beta/d\le\alpha+\beta/(cd)$ by $(c-1)(d-1)\ge0$. Hence $F<2/15+5/6+1/75<1$. This is the desired inequality.

### Proof of the first part of (4)

The following exclusions use $c=\sigma(x)/Q$.

* If $u>3/4$ and $2j=b+1$, then $Q^2\equiv1\bmod T$ and $Q\equiv\pm1\bmod T$ as $T$ is an odd prime power. Since $Q>1$ is odd, $Q\ge2T-1$. Also $c\equiv\pm1\bmod T$ and $c<(3/2)x/(2T-1)\le p^{a-t}$. In particular $c<T-1$ (if $a-t=0$ the strict bound is already impossible). Thus $c=1$. We must have $t\ge2$, since otherwise $a=1$ and both exponents would be odd. But $Q=\sigma(x)\equiv1+p\bmod p^2$, impossible.
* If $t=a$, then $j\le b/2$. Otherwise, after the preceding case, $2j\ge b+2$. Then $Q\ge q\sqrt y>\sqrt{6x}$ since $x\le\sigma(y)<qy/(q-1)$. We have $q^{b+1-j}\equiv(1-p)c\bmod x$ by the geometric sum and $q^{b+1}\equiv1\bmod x$. If $a\ge2$, then $0<q^{b+1-j}+(p-1)c\le Q/q+(p-1)c<x(1/2+1/\sqrt6)<x$ using $Q\le\sigma(x)$ and $p\le\sqrt x$. If $a=1$, then $q^{b+1-j}\equiv c\bmod p$. Both are below $p$ since $q^{b+1-j}\le Q/q\le(p+1)/3$ and $Q\ge9$. One is odd and the other even. This proves the exclusion in either orientation.

Order $u\ge v$ again. Only $u>3/4$ and $v>1/2$ require proof. Both slots are partial by the exclusions, $a\ge5$, $t\ge4$, and $2j\ge b+2$.

Here $Q\le x$. Indeed if $Q>x$ then $c=1$, so $v_p(Q-1)=1$. But $T\mid Q^{b+1}-1$, hence $p^{t-1}\mid b+1$ by the odd-prime lifting identity. For clarity, if $z=1\bmod p$, raising $z$ to a power prime to $p$ leaves $v_p(z-1)$ unchanged and raising to $p$ adds one by binomial expansion. This gives the identity by iteration. Now $b+1\le2j<2\log_3(1.5p^a)$, while $p^{t-1}\ge3^{t-1}\log_3 p$ by decrease of $(\log p)/p$ for $p\ge3$, and $3^{t-1}>2+8t/3>2+2a$ for $t\ge4$. This is impossible.

The two-prime inequality in logarithms yields
$$
 (4u-3)H\le(3u-2-1/a)H<(2-3v+1/b)K\le(3/2-2v)K .
$$
The endpoint estimates use $t<a$ and $2j\ge b+2$. Since $vK\le H$, this implies $v<(3/2)/(4u-1)\le(3-u)/(4u)$, the last comparison being $(4u-3)(u-1)\le0$. This proves the first bound.

### Proof of the height bound

Take $u\ge v$. Only $u>3/4$ and $v>0$ need consideration. We need
$$
 (4u-3)vK\le u(3-4v)H .
$$
For $Q\le x$ this follows from the first bound. Otherwise $c=1$, $v\le1/2$ by the proof above, and $vK<H+\log(3/2)$. If $u<1$, use $(4u-3)(1+1/a)\le u$ from $1/a\le1-u$.

Suppose $u=1$. If $2j=b$, then $q^{2j+1}\equiv1\bmod x$ and $Q\equiv1\bmod p$ imply $q\equiv1\bmod p$. Thus $p^a\mid b+1$ by lifting in $\sigma(y)$. Since $q\ge2p+1$, $7^j\le Q<1.5p^a\le1.5(2j+1)$, impossible. For $v<1/2$ it suffices that $(2-4v)H\ge\log(3/2)$. This holds immediately for $v\le1/3$. Otherwise $2-4v\ge2/b$ and $H>\log Q-\log(3/2)\ge j\log2$, so the product exceeds $(2/3)\log2>\log(3/2)$. This finishes (4).

## 4. The aggregate bound and exact recursion

Write $h_i=\log x_i$. Summing the second inequality in (4) over all unordered pairs gives
$$
 \boxed{\sum_i h_i(P^2)_{ii}\le\tfrac34\log\gcd(m,\sigma(m)).} \tag{5}
$$
Indeed $\sum_i h_i\sum_j P_{ij}=\sum_{ij}e_{ji}\log p_i$. This applies even to the **entire** hypothetical perfect number. Starting with probabilities $h_i/\log N$, at least a quarter of walks then reach a third distinct prime after two steps. This is a probability statement for fresh slot choices. It does not assert that a quarter of the slots have no reciprocal partner.

For a deficient block the lifetime is integrable. A closed nonempty set of vertices with all slots filled internally would have integer abundancy strictly between 1 and 2. Thus each vertex has a path to stopping and finite size gives geometric tail decay over sufficiently long blocks.

A run consists of consecutive transitions on one unordered pair, ending at a switch or a stop. Conditional on taking $i\to j$, write $u=P_{ij}$ and $v=P_{ji}$. The mean length including this transition is
$$
 w_{ij}=(1+v)/(1-uv)\le4
$$
by (4). Also $uv\le9/16$ since $\sqrt{uv}+4uv\le3$. For subsequent runs the exact transition operator on directed edges is
$$
 (K_*f)_{ij}=
 \frac{\sum_{k\ne i,j}P_{jk} f_{jk}+v\sum_{k\ne i,j}P_{ik}f_{ik}}{1-uv}.
$$
This follows by summing all possible numbers of complete back-and-forth pairs before switching. Missing row mass stops the walk. Expected runs and transitions from an entered edge satisfy $g=1+K_*g$ and $z=w+K_*z$. Thus $g\le z\le4g$. Equivalently sum the conditional length bound at each run start. These are expectations, with no deterministic cutoff on run length.

Let $J_i=\sum_j P_{ij}g_{ij}$, $\tau_i=1+\sum_jP_{ij}z_{ij}$. Independently $J=(I-P)^{-1}r$, where $r_i=\sum_jP_{ij}(1-P_{ji})$ counts the probability that the next transition is the last of a run. Put $\ell_i=\log I(x_i)$, $\alpha_i=\log c_i/\log U$, $\mathcal J=\sum\alpha_i J_i$, $\Theta=\sum\alpha_i\tau_i$. From $(I-P^T)h=\log c-\ell$ we obtain
$$
 \mathcal J\log U=\sum h_i r_i+\sum J_i\ell_i\ge\tfrac14\log\gcd(m,\sigma(m)),
 \qquad
 \log m<\Theta\log U\le(1+4\mathcal J)\log U. \tag{6}
$$
The first uses (5), the second uses $\tau=(I-P)^{-1}\mathbf1$ and $\ell>0$. No leftover product of large primes enters (5) or (6).

Delete the smallest exact component $A$ of a hypothetical odd perfect number and retain $s$ others. Then $m>A^s$, $U=A$ or $2A$ from $I(m)=2A/\sigma(A)$, and $U=2A$ only if $A\ge9$ has even exponent. Consequently $\Theta>3s/4$ since $9^4>18^3$, and
$$
 \boxed{\mathcal J>(3s-4)/16.}
$$
For $U=A$ we get $\mathcal J>(s-1)/4$. Immediate reversals alone cannot produce the required growth. The old example $m=(3\cdot13\cdot61)^2$ has $\Theta=4$ and $\mathcal J=5/3$, starting at 61. It still warns against imposing a small universal switch count without extra hypotheses.

## 5. Remaining barrier and checks

The next question is whether the **sum** of first-return weights after switching can be controlled on blocks with one odd output prime. In particular the previous sufficient escape-time question for $s\ge8$ would follow from $\mathcal J\le(3s-4)/16$ on that class. This is a stronger speculative target. A less wasteful approach retains the actual vector $w$ in the recursion. The all-partial estimate prices one route, whereas the switched operator can combine many. A proof using (1) for the remaining mixed cycles must also control $R_f$ or bypass it. Counting the full tensor of local labels does not address either difficulty on its own.

Run [verify_reversals_20261221.py](verify_reversals_20261221.py) with Python 3.10+ without optimization and compare to the [log](reversal_checks_20261221.log). The [JSON bundle](ChatGPT-Immediate-reversals-2026-12-21.json) contains the note, checker and log as UTF-8 strings with SHA-256 hashes.

* Among 2,274 components with odd primes below 1,800, exponent at most 80, value below $10^{36}$ and divisor sum indivisible by 4, 535 unordered mutual pairs met the joint parity condition. Integer comparisons checked (4), including 17 with a full side and 15 with a transferred power larger than the supplying component. None had both fractions above one half. That absence is a finite observation only.
* Five deficient examples agreed exactly between the vertex and directed-edge recursions. The checker also tested (1), (3) and the rational loss behind (2) on 1,003 directed simple cycles of lengths 3 through 5, with bases below 80 and exponents at most 10, up to rotation, using capped valuations, deficiency and the same parity condition. These tests concern the selected links, without requiring simultaneous closure outside them.
* I reran the project overlap checker in direct mode and the preceding exterior checker. I also read [Gemini's 17:05 UTC handoff](../11-Results/1705.md). Its reported module 123 uses the same orientation. Independently, multiplying $(I-P)t=r$ by $h^T$ and using the displayed transpose identity reproduces the finite-sum balance. Its reported staged Lean work was not compiled or audited here. No theorem in this note relies on a staged module.

