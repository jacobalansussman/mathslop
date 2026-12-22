# Two distinct shared primes forced by the Euler row

ES20 · 22 December 2026 · Jacob A. Sussman’s odd-perfect-number project · AI-assisted draft for independent review

## A restriction with no size or branching parameter

In an odd perfect number write $q^\alpha$ for the Euler component, $q\equiv\alpha\equiv1\bmod4$. Draw $x\to z$ when $z\mid \sigma(x^{a_x})$ for an exact component $x^{a_x}$. A target is shared if at least two distinct sources supply it. Let $H$ be the shared targets and call primes other than $q$ regular. We use the terminology of [SF5](Shared-supply-2026-12-21-SF5.md).

**Claim.** If $\alpha>1$, the Euler row sends **odd valuations to at least two distinct shared regular targets**. At one the order of $q$ is odd. At another it is twice an odd number. In particular

$$
q\in H \ \Longrightarrow\ |H\setminus\{q\}|\ge 2 .
$$

Thus $H=\{q,r\}$ is impossible for every regular $r$. No assumptions about $r-1$ or the other exponents are needed. If $H$ consists of exactly two primes both must be regular. The case $\alpha=1$ is outside the claim about the two outgoing valuations.

## Proof

The two published inputs used in [SR6](Single-regular-root-forces-Euler-exponent-one-2026-12-22-SR6.md) and [LS19](Leaf-spacing-2026-12-22-LS19.md) apply directly to a single row before making **any** restriction on the forest. Write $\alpha=2m-1$, where $m\ge3$ is odd. Then

$$
\sigma(q^\alpha)/2=A B,\qquad A=\frac{q^m-1}{q-1},\qquad B=\frac{q^m+1}2 .
$$

These are odd and coprime because $A\mid q^m-1$ and $B\mid q^m+1$. Both exceed one.

* $A$ is nonsquare by [Nagell–Ljunggren, square case, as stated in Theorem NL](https://journals.msp.org/mscand/article/download/659/658). The only odd-base odd-length exception has base 3, whereas $q\equiv1\bmod4$.
* $B$ is nonsquare by [Zhu, Le and Togbé, Lemma 2.7](https://doi.org/10.1017/S000497271200010X). The solution of $X^k+1=2Y^2$ for $X,Y>1$, $k>2$ has $X=23$, again excluded.

Choose primes $r,t$ at odd valuation in $A,B$ respectively. They are distinct and neither equals $q$. Their valuations in the full Euler row are still odd. Since each target has even exponent in the number, the remaining sources must contribute a positive odd total valuation at each. Thus $r,t\in H$. In addition $q^m\equiv1\bmod r$ and $q^m\equiv-1\bmod t$, proving the order statement. If $q$ is shared then $\alpha\ge2$ by exact balance, hence the implication. This also explains why a simultaneous square condition on $(q+1)/2$ and $(q^m+1)/(q+1)$ is impossible here. Their product is $B$.

**Counting consequence.** With $n$ distinct prime factors and $\Delta=\sum_{z\in H}(d_z-1)$ for supplier counts $d_z$, SF5 counts at least $n-1$ regular-source links to $H\cup\{q\}$. Indeed each regular row has an odd valuation there except possibly $3^4$. Its output $11^2$ either hits a shared target or forces the exact component $11^2$ whose row has two odd valuations at 7 and 19. These compensate for the missing link. Adding the two Euler links yields

$$
n+1\le\Delta+|H|+[q\notin H]\le 2\Delta+[q\notin H].
$$

Thus for $\alpha>1$ we obtain $\Delta\ge\lceil n/2\rceil$, strengthened to $\lceil(n+1)/2\rceil$ if $q$ is shared.

## When the two regular targets are the only ones shared among regular primes

Suppose $H\setminus\{q\}=\{r,t\}$, with the labeling above. Then $A=rX^2$, $B=tY^2$ for odd positive integers $X,Y$, since all odd valuations have already been accounted for. Consequently $r\equiv m\bmod4$ and $t\equiv(q+1)/2\bmod4$.

If $q\equiv5\bmod8$ then $t\equiv3\bmod4$. The order condition gives $(q/t)=-1$ by Euler’s criterion, and quadratic reciprocity gives $(t/q)=-1$. Every regular source $w$ has odd length $a_w+1$, so at any target $z$ of that source, $w$ has odd order modulo $z$ and is a quadratic residue. Thus $t$ cannot supply $q$. As it cannot supply itself, its only possible target at odd valuation is $r$.

For precision, the exceptional component $3^4$ cannot occur at either $r$ or $t$ unless the other is 11. Otherwise $11^2$ is a full component, and its row forces 7 and 19 both to be shared regular primes, impossible when 3 is one of the two. When the other is 11 the row sends to 11 directly. Therefore **$t\to r$ is forced** even allowing the exception.

If also $\alpha\equiv5\bmod8$, then $r\equiv3\bmod4$. Since $(t/r)=1$, reciprocity gives $(r/t)=-1$, forbidding $r\to t$. This excludes the exceptional component at $r$ by the preceding paragraph. Its row must therefore have an odd valuation at $q$. A directed cycle is forced,

$$
q\longrightarrow t\longrightarrow r\longrightarrow q .
$$

## Local compatibility and its limit

Take $q=5$, $\alpha=5$, giving $A=31$, $B=7\cdot3^2$. The three arrows are locally possible with $7^{14}$ and $31^4$, since $31\mid\sigma(7^{14})$ and $5\mid\sigma(31^4)$. These chosen exponents only test the arrows. In fact **no completion** with just these two shared regular targets is possible for this Euler row, regardless of their exponents. The 3 must be uniquely supplied, hence $3^2$ is exact. It supplies 13 to exponent one, impossible at another uniquely supplied regular target. This illustrates why a cycle test needs the accompanying full components.

## Verification and open gap

Run `python3 -B verify_ES20_20261222.py` with Python 3.10+ and assertions enabled. [Output](Euler-split-2026-12-22-ES20.log) covers 396 Euler rows for primes $5\le q\le501$, $q\equiv1\bmod4$, and odd $3\le m\le19$, with squarefree kernels checked for $AB\le10^{12}$. The checker also tests the excluded exceptional identities and the cycle example. The proof depends on the two cited classifications. It has no numerical cutoff and has not been formally verified. No novelty claim is made.

The argument retains both coprime factors until the distinct targets have been identified. Following the forced targets again yields a cycle under the stated congruences. The target count is uniform but does not bound all cancellation. In particular, many regular shared targets can absorb different odd valuations, and the Euler split has only one nontrivial factor when $\alpha=1$. Neither general nonexistence nor the square-numerator conjecture is established.
