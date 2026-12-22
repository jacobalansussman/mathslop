# The Euler prime cannot be the unique root

21 December 2026 · ER5 · Research draft for independent review

## Result and status

In the single-supplier forest of a hypothetical odd perfect number, the root set cannot be the singleton consisting of the Euler prime:

$$
\boxed{\operatorname{Roots}\ne\{q\}.}
$$

The proof is exponent-unbounded. It uses the classical square case of the Nagell--Ljunggren theorem, quoted as Theorem NL in Bugeaud and Mihăilescu, *Math. Scand.* 101 (2007), 177–183. The exact forest and residual-cofactor identities used here were established in SF5 and independently reported in the later root-transfer work. This is not a proof that odd perfect numbers do not exist. No novelty or Lean-verification claim is made.

Source: [Bugeaud and Mihăilescu, Theorem NL, pp. 177–178](https://journals.msp.org/mscand/article/download/659/658).

## 1. The single-root identities

Let

$$
N=q^\alpha\prod_{w\in T}m_w
$$

be a hypothetical odd perfect number in Euler form. Thus (q\equiv\alpha\equiv1\pmod4), while every regular component (m_w=w^{a_w}) is a square.

Retain the complete payment to every prime having a unique supplier, producing the single-supplier forest. For a vertex (w), let

$$
c_w={\sigma(m_w)\over\prod_{u\in\operatorname{Ch}(w)}m_u}
$$

be its residual cofactor. The exact factorization gives

$$
\prod_w c_w=2\prod_{r\in\operatorname{Roots}}m_r,
$$

and every odd prime in every (c_w) is a root prime.

Assume for contradiction that (\operatorname{Roots}=\{q\}). Since (q\nmid\sigma(q^\alpha)), the Euler residual has no factor (q). It is even and supported only on 2 and (q), hence

$$
\boxed{c_q=2.}\tag{1}
$$

For every regular vertex (w), (c_w) is odd and supported only on (q), so (c_w=q^{b_w}) for some (b_w\ge0). Product conservation gives

$$
\boxed{\sum_{w\in T}b_w=\alpha.}\tag{2}
$$

Equation (1) also gives

$$
\boxed{\frac{\sigma(q^\alpha)}2=prod_{u\in\operatorname{Ch}(q)}m_u.}\tag{3}
$$

The right side is a product of regular components and is therefore a square.

## 2. Euler exponent at least five

Suppose first that (\alpha\ge5). Put

$$
m={\alpha+1\over2}.
$$

Because (\alpha\equiv1\pmod4), (m\ge3) is odd. Factor (3) as

$$
\frac{\sigma(q^\alpha)}2
=\frac{q^m+1}{2}\cdot\frac{q^m-1}{q-1}.
\tag{4}
$$

The second factor is odd. Any common divisor of the two factors divides both (q^m+1) and (q^m-1), so the factors are coprime. Since their product is a square, each factor is a square. In particular,

$$
\frac{q^m-1}{q-1}=y^2.\tag{5}
$$

The square case of Theorem NL says that the only solutions with base greater than one and length greater than two are

$$
\frac{3^5-1}{3-1}=11^2,
\qquad
\frac{7^4-1}{7-1}=20^2.
$$

Here (m) is odd, so (5) would force (q=3,m=5). But an Euler prime satisfies (q\equiv1\pmod4). This is impossible.

Notice that the other simultaneous square ((q^m+1)/2) is unnecessary. The already-established odd geometric-sum classification closes this branch immediately.

## 3. Euler exponent one

It remains to exclude (\alpha=1). Equation (2) says that exactly one regular vertex (z) has (c_z=q); every other regular vertex has (c_w=1).

A regular leaf has (c_w=\sigma(m_w)>1), so (z) is the unique leaf. The Euler root is not a leaf because (c_q=2<\sigma(q)=q+1). A finite rooted tree with exactly one leaf is a path.

Every internal regular vertex (w\ne z) therefore has exactly one child (u), and

$$
\sigma(m_w)=m_u.
$$

The right side is a square. By the same square case of Theorem NL, the only odd-base, odd-length possibility is

$$
m_w=3^4,qquad m_u=11^2.\tag{6}
$$

Distinct vertices have distinct prime bases, so the path has at most one internal regular vertex.

If it has none, the path is (q\to z). Equations (c_q=2) and (c_z=q) give

$$
q+1=2m_z,qquad \sigma(m_z)=q.
$$

For an odd prime power (m_z=r^a>2),

$$
\frac{\sigma(m_z)}{m_z}<\frac r{r-1}\le\frac32,
$$

whereas ((2m_z-1)/m_z>3/2). Contradiction.

If the path has one internal regular vertex, (6) forces the leaf to be (11^2). But then

$$
c_z=\sigma(11^2)=133=7\cdot19,
$$

which cannot equal the prime (q). This is the final contradiction.

Therefore (\operatorname{Roots}\ne\{q\}) for every hypothetical odd perfect number.

## 4. Consequences and remaining branches

The root alternatives now reduce to

1. no roots, the Hamiltonian pure-transfer branch;
2. one regular root, which necessarily has the Euler prime as a direct child unless the classical square theorem already gives a contradiction;
3. at least two roots, where exact cut duality and the square-cut/parity-hub dichotomy apply.

This eliminates the entire singleton-Euler-root branch without an exponent cutoff. It does not eliminate a singleton regular root because the Euler child has an odd exponent and prevents the root divisor sum from being a square.

The next arithmetic target remains the no-square-cut parity hub. ER5 removes one possible terminal object for the recursion: the Euler prime cannot be the only root left after compression.

## 5. Reproduction and verification boundary

Run

```sh
python3 -B verify_single_euler_root_20261221_ER5.py
```

with Python 3.9+ and assertions enabled. The checker verifies the factorization and coprimality in (4) for 56,250 pairs with (q<20000) and (5\le\alpha\le201), the exponent-one path inequalities, and the two exceptional square identities listed in Theorem NL. It found no square half-sigma in its finite range.

Theorem NL is an external published input. The earlier notes supply the forest identities. No formal verification is claimed.
