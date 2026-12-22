# Exponent-spectrum escape and the order-labeled cancellation core

21 December 2026 · for independent review

## Status

The local order lemma and exponent-spectrum escape theorem below are elementary, unconditional consequences of odd perfection, subject to independent review. The numerical work only checks the local lemma and illustrates residue densities; it is not used in the proof. The final recursive program is an open proof obligation. Nothing here proves that odd perfect numbers do not exist, and no novelty or formal-verification claim is made.

This note advances the global cancellation program by finding an entire class of prime-power targets that a prescribed collection of exponent layers cannot supply at all. Their full multiplicities must escape to the complementary layers.

## 1. Local order dichotomy

Let $p,r$ be odd primes and $a\ge1$. If

$$
r\mid\sigma(p^a)=1+p+\cdots+p^a,
$$

then one of the following holds:

$$
\boxed{
r\mid a+1
\quad\text{or}\quad
\gcd(r-1,a+1)>1.
}\tag{1}
$$

Indeed, $p=r$ is impossible because $\sigma(p^a)\equiv1\pmod p$. If $p\equiv1\pmod r$, then $\sigma(p^a)\equiv a+1\pmod r$, giving the first alternative. Otherwise the multiplicative order $d=\operatorname{ord}_r(p)>1$ divides both $a+1$ and $r-1$, giving the second.

Equivalently,

$$
\boxed{
\gcd\bigl(r(r-1),a+1\bigr)=1
\quad\Longrightarrow\quad
r\nmid\sigma(p^a)
\text{ for every odd prime }p.
}\tag{2}
$$

The statement is uniform in the sizes of both primes.

## 2. Exponent-spectrum escape theorem

Assume that

$$
N=\prod_{p\in S}p^{a_p}
$$

is an odd perfect number. Let $\mathcal A$ be any nonempty finite collection of **even** exponent values occurring among the regular prime factors of $N$. Define

$$
W_{\mathcal A}
=\prod_{p:\ a_p\in\mathcal A}p^{a_p},
\qquad
H_{\mathcal A}=N/W_{\mathcal A},
\qquad
K_{\mathcal A}=\operatorname{lcm}_{a\in\mathcal A}(a+1).
$$

Inside those layers, select the internally incompatible targets

$$
F_{\mathcal A}
=\left\{r\mid W_{\mathcal A}:
\gcd\bigl(r(r-1),K_{\mathcal A}\bigr)=1\right\}
$$

and their complete component product

$$
M_{F}=\prod_{r\in F_{\mathcal A}}r^{a_r}.
$$

### Theorem

$$
\boxed{
M_F\mid\sigma(H_{\mathcal A}),
\qquad
M_F<2H_{\mathcal A}.
}\tag{3}
$$

### Proof

Take $r\in F_{\mathcal A}$ and a source prime $p\mid W_{\mathcal A}$. Its exponent $a_p$ belongs to $\mathcal A$, so $a_p+1\mid K_{\mathcal A}$. Hence

$$
\gcd\bigl(r(r-1),a_p+1\bigr)=1.
$$

By (2), $r\nmid\sigma(p^{a_p})$. Thus **no component in any selected exponent layer supplies even one copy of $r$**.

Exact valuation balance in $\sigma(N)=2N$ says that all $a_r$ required copies of $r$ must therefore come from components in $H_{\mathcal A}$. Multiplicativity gives

$$
r^{a_r}\mid\sigma(H_{\mathcal A}).
$$

Multiplying over the distinct targets proves the divisibility in (3). If $F_{\mathcal A}$ is empty, the strict inequality is immediate because $H_{\mathcal A}>1$. Otherwise $M_F>1$, and $H_{\mathcal A}$ is a nontrivial proper divisor of $N$, hence deficient:

$$
\sigma(H_{\mathcal A})<2H_{\mathcal A}.
$$

This completes the proof.

An equivalent mass form is

$$
\boxed{M_FW_{\mathcal A}<2N.}\tag{4}
$$

If every base in the selected layers is incompatible, so that $M_F=W_{\mathcal A}$, then

$$
\boxed{
W_{\mathcal A}^2<2N,
\qquad
H_{\mathcal A}>\sqrt{N/2}.
}\tag{5}
$$

No products of shared primes, path-injectivity assumptions, dimension bounds or estimates for individual prime sizes occur.

## 3. Concrete layers

For a single exponent layer $a$, the obstruction is controlled by $a+1$.

- **Exponent 2.** Here $a+1=3$. Every exponent-two prime $r\equiv2\pmod3$ is internally incompatible. Therefore
  $$
  \prod_{\substack{r\mid N,\ a_r=2\\r\equiv2\ (3)}}r^2
  \mid
  \sigma\!\left(N\Big/\prod_{a_p=2}p^2\right)
  $$
  and the left side is less than twice the entire component mass outside the exponent-two layer.
- **Exponent 4.** Here $a+1=5$. Every exponent-four prime other than 5 whose residue is $2,3$, or $4\pmod5$ must receive all four copies from outside the exponent-four layer.
- **Exponent 8.** Here $a+1=9$. Again every target $r\equiv2\pmod3$ is incompatible with the whole exponent-eight layer.
- **Layers 2 and 4 together.** Here $K=15$. Targets with $r\notin\{3,5\}$, $r\not\equiv1\pmod3$, and $r\not\equiv1\pmod5$ cannot be supplied by either layer.

For fixed odd $K$, the Dirichlet/CRT density among primes away from the divisors of $K$ is

$$
\boxed{
\vartheta(K)=\prod_{\ell\mid K}\left(1-\frac1{\ell-1}\right),
}\tag{6}
$$

where $\ell$ runs over distinct prime divisors. This is only an ambient density; it does not prove that OPN prime factors are equidistributed. It does show that the escape class is arithmetically substantial rather than a finite exceptional list.

## 4. The residual core has canonical order labels

Suppose an edge remains internal to $W_{\mathcal A}$, from a source $p^{a_p}$ to a target $r$. Apart from the exceptional case $r\mid a_p+1$, the proof of (1) supplies a canonical nontrivial label

$$
d=\operatorname{ord}_r(p)>1,
\qquad
d\mid a_p+1,
\qquad
d\mid r-1.
\tag{7}
$$

Thus all cancellation not forced to escape is supported on a finite divisor lattice of $K_{\mathcal A}$. The next recursive object is not an unstructured prime graph: it is an **order-labeled tensor** whose source coordinate carries $a_p+1$, whose target coordinate carries $r-1$, and whose edge label divides both.

This suggests a precise higher-order recursion:

1. remove the label-1 class by Theorem (3);
2. partition the surviving edges by a chosen prime divisor $\ell\mid d$;
3. apply the same cut argument to the induced $\ell$-compatible blocks;
4. charge an edge only at the first partition level that separates its source and target.

The last clause prevents artificial multiplication of a shared prime across recursive levels.

## 5. First-separation identity for a partition tree

Let a rooted tree recursively partition a set of prime components. At an internal node $V$ with children $V_1,\ldots,V_t$, let $X_V$ be the product, with valuation multiplicity, of divisor-sum prime occurrences whose source and target lie in different children of $V$.

Every occurrence whose endpoints finish in different leaves is counted in exactly one $X_V$: the node $V$ that is the least common ancestor of its two leaves. Hence

$$
\boxed{
\prod_{V\text{ internal}}X_V
=\text{product of all occurrences crossing the final leaf partition},
}\tag{8}
$$

with each occurrence counted once, independently of recursion depth.

Equivalently, if $C_V$ denotes the incoming cut product of a block and $V_1,\ldots,V_t$ partition it, then

$$
\boxed{
\prod_{i=1}^t C_{V_i}=C_VX_V.
}\tag{9}
$$

Iterating (9) yields (8). This is the clean tensor-accounting rule sought in the recursive approach: recursion itself does **not** create an uncontrolled product at every level.

## 6. Exact remaining gap

The theorem disposes of all targets with no common order label. The unresolved core consists of targets whose $r-1$ shares a nontrivial divisor with at least one selected length $a+1$, plus the finitely supported exceptional targets $r\mid K$.

The central missing theorem can now be stated narrowly:

> **Order-labeled capacity incompatibility.** In an odd-perfect divisor-sum network, the internally labeled edges (7), counted once by (8), cannot simultaneously supply the full exponent capacity of every target left after the escape class (3) is removed.

A weak version bounding the internally supplied component mass by a fixed power of the escaped mass would already advance the global proof. Neither that statement nor general nonexistence is proved here.

## 7. Exact computation

`verify_exponent_spectrum_escape_20261221.py` performs:

- 4,455,560 exact triples $(p,r,a)$ with odd primes $p,r\le5000$ and even $2\le a\le20$;
- 13,343 observed divisibility hits, every one satisfying (1);
- 1,148,433 cross-layer nondivisibility tests for seven exponent spectra;
- an exact prime sieve through one million comparing the empirical incompatible-class frequencies with (6).

For example, the empirical proportions are approximately $0.50021$ for $K=3$, $0.75008$ for $K=5$, $0.37522$ for $K=15$, and $0.28113$ for $K=1155$, matching the predicted densities $1/2,3/4,3/8,9/32$. These are checks and illustrations only.

Run:

```sh
python3 -B verify_exponent_spectrum_escape_20261221.py
```
