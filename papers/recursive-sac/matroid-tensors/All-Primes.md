# Keeping one word fixed while the prime changes

[Paper and verification scope](../../matroid-towers/research/all-primes/) · [Earlier expansion result](Expansion.md) · [Research index](../../matroid-towers/research/)

Research draft for independent review.

## The step that combines the separate obstructions

An incidence certificate in characteristic $p$ gives a weighted sum of finite subgroup averages. The usual rank obstruction requires knowing the ranks of those averages. For the matroid question a candidate matrix approximation is free to change them.

Adjoin a cyclic group with generator $z$ and use the idempotent $e=1-P_{\langle z\rangle}$. Twist each local subgroup by all homomorphisms to that cyclic group. On $e$ the resulting $\ell^2$ projections are orthogonal and conjugate with sum $e$. Thus the desired equal ranks follow within this part of every representation. A rectangular matrix factorization now forces $e$ to have rank zero in characteristic $p$.

The word $ztzt^{-1}$ has infinite order after adjoining one free letter. Its difference from the identity is a sum of two products through $e$. Identify these words across the primes by amalgamating infinite cyclic subgroups. The finite-presentation embedding preserves each finite certificate. All prime-specific inequalities now measure the rank of the same word difference.

## The quantitative issue

For generator matrices $A$ with maximum normalized relator error $\eta(A)$ the proof gives, in each fixed positive characteristic,

$$
\frac{\operatorname{rk}(I-h(A))}{d}\le C_p\eta(A).
$$

The constants come from finite expansions in the relator ideal and depend on the prime. They cannot simply be replaced by a common bound. Characteristic zero admits an exact infinite ranked action with $1-h$ invertible. A successful negative proof must exclude its approximation by finite matrices in characteristic zero and along unbounded primes.

The earlier expansion example warns against using the growth of exact representations to infer such an exclusion. Equation (2) in the new paper keeps the errors on the finite matrices themselves.
