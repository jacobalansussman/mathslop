# Unbounded cyclotomic lifts and the cycle-level loss that survives

21 December 2026 · for independent review

## Status

The unbounded-lift theorem uses classical Hensel lifting and Dirichlet's theorem on primes in arithmetic progressions. The uniform-layer cycle theorem is elementary. The explicit examples are exact computations. These results rule out a tempting local route but do not prove the existence of any odd perfect factor network, much less an odd perfect number. No novelty or formal-verification claim is made.

The conclusion is useful for the central program: the residual order-labeled core from `Exponent-spectrum-escape-2026-12-21.md` cannot be controlled by a pointwise valuation ceiling. The needed theorem must be global—about cycle pressure, branching, or repeated height payment.

## 1. Unbounded lift theorem

Let $d>1$ be odd and let $r$ be a prime with

$$
r\equiv1\pmod d.
$$

### Theorem

For every integer $E\ge1$, there are infinitely many primes $p$ such that

$$
\boxed{v_r(\Phi_d(p))=E.}\tag{1}
$$

Consequently, with the fixed even source exponent $a=d-1$,

$$
\boxed{v_r(\sigma(p^{d-1}))=E}\tag{2}
$$

for infinitely many prime bases $p$.

### Proof

Because $d\mid r-1$, the group $(\mathbb Z/r\mathbb Z)^\times$ contains an element $x$ of exact order $d$. Thus

$$
\Phi_d(x)\equiv0\pmod r.
$$

The root is simple. Indeed $x$ is a root of $X^d-1$, whose derivative is $dX^{d-1}$; this is nonzero modulo $r$ because $r\nmid d x$. Hence Hensel's lemma gives a unique lift $x_E\pmod{r^E}$ that is a root of $\Phi_d$ modulo $r^E$, and exactly one of the $r$ residue classes above $x_E$ is a root modulo $r^{E+1}$.

Choose any other lift

$$
b\equiv x_E\pmod{r^E},
\qquad
b\not\equiv x_{E+1}\pmod{r^{E+1}}.
$$

Then

$$
v_r(\Phi_d(b))=E,
\qquad
\gcd(b,r)=1.
$$

Dirichlet's theorem supplies infinitely many primes

$$
p\equiv b\pmod{r^{E+1}}.
$$

Every such prime has the same exact valuation, proving (1). Since $\Phi_d(p)\mid\sigma(p^{d-1})$ and in fact $\sigma(p^{d-1})=\Phi_d(p)$ when $d$ is prime, (2) holds as written for prime $d$. For composite odd $d$, (1) still gives an exact $r$-adic contribution from the $d$-th cyclotomic factor of $\sigma(p^{d-1})$; the other cyclotomic factors have orders properly dividing $d$ and are not divisible by $r$, so (2) also follows.

Thus even a fixed order label $d$ permits arbitrarily deep prime-power transfer. Any conjecture of the form

$$
v_r(\Phi_d(p))\le C(d)
$$

is false.

## 2. Exact examples at the first nontrivial label

Take $d=3$, $r=7$. The checker finds primes $p$ with

$$
v_7(p^2+p+1)=E
$$

for every $1\le E\le7$:

| $E$ | least prime found by the checker |
|---:|---:|
| 1 | 11 |
| 2 | 67 |
| 3 | 1,733 |
| 4 | 5,849 |
| 5 | 68,581 |
| 6 | 553,277 |
| 7 | 5,682,119 |

These are exact divisibility examples, not partial OPN networks. For instance

$$
7^2\mid67^2+67+1.
$$

They directly refute the idea that a repeated order label carries only one valuation unit.

## 3. High lifts still pay height

The lift depth is unbounded, but it is not free. Since

$$
\Phi_d(p)=\prod_{\substack{1\le j\le d\\(j,d)=1}}(p-\zeta_d^j)
$$

and every complex factor has absolute value less than $p+1$, (1) implies

$$
\boxed{
E\log r<\varphi(d)\log(p+1).
}\tag{3}
$$

So a global argument may charge lift depth to source height. What fails is only a size-free local cap.

## 4. Uniform loss on every fixed-exponent cycle

There is nevertheless a clean cycle-level statement. Assume a hypothetical OPN and fix an even regular exponent $a\ge2$. Consider a directed simple cycle of distinct primes in the exponent-$a$ layer,

$$
p_0\to p_1\to\cdots\to p_{k-1}\to p_0,
\qquad
p_{i+1}\mid\sigma(p_i^a).
$$

Put

$$
e_i=v_{p_{i+1}}(\sigma(p_i^a)),
\qquad
w_i=e_i/a.
$$

Exact OPN capacity gives $0<w_i\le1$. Every cycle of distinct ordered primes contains an ascent $p_{i+1}>p_i$. At such an edge, if $e_i\ge a$, then

$$
p_{i+1}^a
\le\sigma(p_i^a)
<(p_i+1)^a
<p_{i+1}^a.
$$

The middle inequality follows by comparing the geometric-series coefficients with the binomial expansion of $(p_i+1)^a$; the last follows because distinct odd primes differ by at least two. This contradiction proves $e_i\le a-1$.

Therefore

$$
\boxed{
\prod_{i=0}^{k-1}w_i\le1-\frac1a.
}\tag{4}
$$

This is independent of the number and sizes of primes. For $a=2$, it recovers the square-layer fact that every directed cycle contains a half edge.

## 5. Why one cycle loss is not yet the global theorem

The bound (4) is a fixed loss per **cycle**, not per step. A length-$k$ weighted cycle with $k-1$ unit edges and one edge of weight $c<1$ has spectral radius

$$
\rho=c^{1/k}\longrightarrow1.
$$

For $c=1/2$, the checker gives

$$
\rho_{10}\approx0.9330,
\qquad
\rho_{50}\approx0.9862,
\qquad
\rho_{100}\approx0.9931.
$$

Thus strict-majority acyclicity, one ascent loss, and even a uniform product loss on every simple cycle do not by themselves yield dimension-free absorption. Branching can only make this issue harder.

## 6. The breakthrough is now a pressure theorem

The exponent-spectrum theorem removes label-1 targets. The present theorem shows that the surviving labels can have arbitrary local lift depth. The fixed-exponent cycle theorem guarantees at least one lossy ascent, but its density may tend to zero.

A sufficient global statement must therefore resemble one of the following.

1. **Positive-density loss:** some $\varepsilon>0$ forces at least $\varepsilon k$ genuinely lossy or order-changing edges on every length-$k$ cancellation cycle.
2. **Closed-walk pressure gap:** for every proper Euler-free block $U$,
   $$
   \sum_{p\in U}(P_U^k)_{pp}\le |U|(1-\varepsilon)^k
   $$
   with one $\varepsilon>0$ independent of $|U|$, prime sizes and exponents.
3. **Height-amplified recursion:** repeated use of (3) around an order-labeled cycle forces more total source height than $\log N$, after shared edges are counted once by the first-separation identity.

The third route is the most arithmetic. It permits individual deep Hensel lifts but tries to prove that a globally balanced collection of them cannot close.

## 7. Potential functions

The unbounded local valuations motivate studying cumulative height increases along paths while counting each transfer only at its first separation.

## 8. Reproduction

Run

```sh
python3 -B verify_order_lift_obstruction_20261221.py
```

The checker uses deterministic 64-bit Miller–Rabin, exact Hensel lifting for $d=3,r=7$, 249,995 exact binomial/geometric inequalities, and an exact weighted-cycle control calculation. The infinite existence theorem relies on Dirichlet's theorem, not the finite search.
