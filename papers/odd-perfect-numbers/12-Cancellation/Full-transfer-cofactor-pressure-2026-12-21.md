# Full-transfer cofactors force loss density or boundary expansion

21 December 2026 · for independent review

## Status

The lemmas below are elementary consequences of the exact valuation balance in a hypothetical odd perfect number. The finite arithmetic examples were checked by `verify_full_transfer_pressure_20261221.py`. The conclusion is a genuine uniform-in-prime-size dichotomy, but it does **not** prove that odd perfect numbers do not exist. No novelty or formal-verification claim is made.

This note continues `Order-lift-obstruction-2026-12-21.md`. Individual cyclotomic valuations are unbounded, so a pointwise lift ceiling is impossible. The replacement is to examine what a capacity-saturating transfer must leave behind.

## 1. Exact transfer network

Assume that (N) is an odd perfect number and write

$$
N=\prod_{p\in S}p^{a_p}.
$$

For every odd prime (q\mid N), comparison of (q)-adic valuations in

$$
\sigma(N)=2N
$$

gives the exact capacity identity

$$
\sum_{p\in S}v_q\!\left(\sigma(p^{a_p})\right)=a_q. \tag{1}
$$

Fix an even exponent (a\ge2) and put (S_a=\{p\in S:a_p=a\}). Call

$$
p\Longrightarrow q
$$

a **full transfer in the (a)-layer** when (p,q\in S_a) and

$$
v_q(\sigma(p^a))=a. \tag{2}
$$

Such an edge consumes the entire (q)-capacity in (1).

## 2. Cofactor lemma

### Lemma

For every full transfer (p\Longrightarrow q):

1. (q<p);
2. the integer
   $$
   C_{p,q}:=\frac{\sigma(p^a)}{q^a}
   $$
   is odd and at least (3);
3. no divisor sum other than (sigma(p^a)) is divisible by (q), and (q\nmid C_{p,q}).

### Proof

If (q>p), then distinct odd primes give (q\ge p+2), whereas

$$
q^a\le\sigma(p^a)<(p+1)^a<q^a,
$$

which is impossible. Also (q\ne p) because (p\nmid\sigma(p^a)), hence (q<p).

Now (sigma(p^a)>p^a>q^a), so (C_{p,q}>1). Since (a) is even, (sigma(p^a)) is odd; consequently (C_{p,q}) is an odd integer and (C_{p,q}\ge3). Finally, (2) already supplies all (a) units allowed by (1), proving the exclusivity statement. ∎

The constant (3) is sharp arithmetically: for (a=2),

$$
\sigma(313^2)=313^2+313+1=3\cdot181^2.
$$

This is only a local divisibility example, not an OPN fragment.

## 3. Full-transfer matching escape theorem

Let (F) be a collection of full transfers (p\Longrightarrow q) in (S_a) with distinct sources. Their targets are automatically distinct by (1). Let (T(F)) be the target set and define

$$
C_F=\prod_{(p,q)\in F}C_{p,q}.
$$

### Theorem

$$
\boxed{
C_F\mid\prod_{r\in S\setminus T(F)}r^{a_r},
\qquad
C_F\ge3^{|F|},
\qquad
|F|\le\sum_{r\in S\setminus T(F)}a_r.
} \tag{3}
$$

### Proof

Every target in (T(F)) has its complete valuation capacity consumed by its designated full edge. Therefore no target prime divides any factor of (C_F). For a prime (r\notin T(F)), its exponent in (C_F) is the contribution from only the selected source divisor sums, so (1) bounds it by (a_r). This proves the divisibility.

Every (C_{p,q}\ge3), giving the middle inequality. Applying the total-prime-factor function (Omega) to the divisibility gives

$$
|F|\le\Omega(C_F)
\le\Omega\!\left(\prod_{r\notin T(F)}r^{a_r}\right)
=\sum_{r\notin T(F)}a_r.
$$

The important point is that the last bound counts exponent capacity, not prime size. ∎

## 4. Cycle pressure dichotomy

Consider a simple directed cycle of (k) distinct primes in (S_a). Label an edge **lossy** if its transfer valuation is at most (a-1). Let (ell) be the number of lossy edges, so (m=k-ell) edges are full.

Let (L) be the (ell) targets of lossy cycle edges. Let (Bsubseteq S\setminus C) be the outside primes that divide at least one cofactor of a full cycle edge. Applying (3) only to the (m) full cycle edges gives

$$
\boxed{
k-\ell\le a\ell+\sum_{r\in B}a_r.
} \tag{4}
$$

Equivalently,

$$
\boxed{
\sum_{r\in B}a_r\ge k-(a+1)\ell.
} \tag{5}
$$

Thus every fixed-layer cycle satisfies a prime-size-free alternative:

- it contains many lossy edges; or
- its full-edge cofactors force proportional exponent capacity outside the cycle.

This is the sought weak uniform pressure statement. It has no uncontrolled product of large shared primes: the boundary term is the additive capacity (sum_{r\in B}a_r).

## 5. Dimension-free gap for internally closed cycles

If all full-edge cofactors factor inside the cycle, then (B=\varnothing). Equation (4) gives

$$
\ell\ge\left\lceil\frac{k}{a+1}\right\rceil. \tag{6}
$$

Give a cycle edge normalized weight

$$
w_i=\frac{v_{p_{i+1}}(\sigma(p_i^a))}{a}.
$$

Full edges have weight (1), while lossy edges have weight at most ((a-1)/a). Hence an internally closed cycle obeys

$$
\prod_{i=0}^{k-1}w_i
\le\left(\frac{a-1}{a}\right)^{k/(a+1)},
$$

and therefore

$$
\boxed{
\left(\prod_iw_i\right)^{1/k}
\le
\left(1-\frac1a\right)^{1/(a+1)}<1.
} \tag{7}
$$

This is a spectral-radius-type gap uniform in cycle length and prime sizes for each fixed (a). For the square layer (a=2), it is

$$
2^{-1/3}\approx0.793700526.
$$

## 6. What remains globally

Equation (5) converts the former obstruction into a recursive dichotomy. An almost-unit cycle must export linearly many exponent-capacity units. The remaining theorem must show that repeated exports cannot be recycled indefinitely across layers or back into earlier blocks.

The natural next statement is a **recursive boundary-capacity theorem**: under first-separation accounting, every exported capacity unit is charged once, and either repeated blocks accumulate a uniform density of lossy transfers or the support/capacity grows faster than the finite exponent budget of (N).

Two gaps remain:

1. boundary recipients may have large exponents and absorb many cofactor units;
2. the fixed-(a) gap in (7) tends to (1) when (a\to\infty).

So (3)–(7) provide the local-to-global expansion step, but not yet termination of the recursion.

## 7. Scope of the estimate

The conditional alternative (5) controls external exponent capacity when few edges lose mass.

## 8. Reproduction

Run:

```sh
python3 -B verify_full_transfer_pressure_20261221.py
```

The checker exhaustively factors (sigma(p^2)) for odd primes (p\le20{,}000), verifies all exact square-layer full-transfer examples found, confirms that the cofactor bound (3) is sharp, and checks the finite combinatorial implications of (4)–(7). These computations illustrate the theorem; they are not its proof.
