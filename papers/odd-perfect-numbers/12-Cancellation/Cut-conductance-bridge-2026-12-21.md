# From Euler-free cut denominators to Markov conductance

21 December 2026 · for independent review

## Status

The algebraic bridge below is unconditional once the cut inequality is assumed for the chosen block. The cut inequality itself follows from the still-open cubic denominator conjecture, or from any OPN-restricted replacement that proves the same estimate. The last section explains a remaining spectral gap; it is not a proof of nonexistence.

## 1. Setup

Use the canonical backward supplier kernel

$$
P_{ij}=\frac{v_i(\sigma(j^{a_j}))}{a_i}.
$$

For fixed target $i$, exact valuation balance gives $\sum_jP_{ij}=1$, so $P$ is row stochastic. Let $\pi$ be its stationary distribution and put

$$
h_i=a_i\log p_i,\qquad f_i=\frac{h_i}{\pi_i}.
$$

For an Euler-free set $U$, the incoming physical cancellation from sources outside $U$ is a backward transition from a target inside $U$ to a supplier outside $U$. Therefore the cut product from the companion note satisfies

$$
\boxed{
\log C_U
=\sum_{i\in U}\sum_{j\notin U}h_iP_{ij}
=\sum_{i\in U}\sum_{j\notin U}f_i\pi_iP_{ij}.
}\tag{1}
$$

Define the stationary cut flow and conductance by

$$
Q_\pi(U,U^c)=\sum_{i\in U,j\notin U}\pi_iP_{ij},
\qquad
\Phi(U)=\frac{Q_\pi(U,U^c)}{\pi(U)}.
$$

Let

$$
F_U=\max_{i\in U}f_i,
\qquad
\overline F_U=\frac{\sum_{i\in U}\pi_if_i}{\pi(U)}
=\frac{\sum_{i\in U}h_i}{\pi(U)}.
$$

Equation (1) immediately gives

$$
\log C_U\le F_UQ_\pi(U,U^c).\tag{2}
$$

## 2. A conditional conductance theorem

Suppose the block satisfies the cubic cut estimate

$$
\sum_{i\in U}(a_i-1)\log p_i
\le16\log10+3\log C_U.\tag{3}
$$

Every $i\in U$ is regular, so $a_i\ge2$ is even and

$$
(a_i-1)\log p_i\ge\frac12a_i\log p_i=\frac12h_i.
$$

Combining this with (2)–(3) proves

$$
\boxed{
Q_\pi(U,U^c)
\ge
\frac{\frac12\sum_{i\in U}h_i-16\log10}{3F_U}.
}\tag{4}
$$

After division by $\pi(U)$,

$$
\boxed{
\Phi(U)
\ge
\frac{\overline F_U}{6F_U}
-\frac{16\log10}{3F_U\pi(U)}.
}\tag{5}
$$

This is dimension-free. In particular, if

$$
\overline F_U\ge\theta F_U
\quad\text{and}\quad
16\log10\le\frac\theta4F_U\pi(U),
$$

then

$$
\boxed{\Phi(U)\ge\frac\theta{12}.}\tag{6}
$$

Thus a large Euler-free block on which the inverse-density potential $f=h/\pi$ is not too spiky must have uniformly positive conductance. No factor depending on $|U|$, the largest prime, or the number of shared recipients appears.

The contrapositive is equally useful. If $\Phi(U)$ is small and the additive constant is negligible, then

$$
\frac{\overline F_U}{F_U}\lesssim6\Phi(U).
$$

So a low-conductance block forces a large separation between its maximum potential and its $\pi$-average.

## 3. How this meets the reported Dirichlet identity

For this comparison, assume the following additional energy identity.

$$
\mathcal E_\pi(f)
=\sum_{j\ne q}\delta_j(f_q-f_j)
$$

Under this assumption, the interpretation of (5) is as follows.

- **flat potential on a block** forces a uniform escape/conductance bound;
- **small conductance** forces potential concentration;
- **potential concentration** is visible to $\mathcal E_\pi(f)$.

This gives a rigorous flat-versus-spiky dichotomy at each recursive cut. It is the natural place to apply higher-order recursion: decompose only a spiky block, then apply the same dichotomy to the level set surrounding its high-potential core.

## 4. Remaining breakthrough

The bridge does not yet close the proof. One still needs a dimension-free theorem of one of the following equivalent flavors.

1. **Energy ceiling:** an arithmetic upper bound on $\mathcal E_\pi(f)$ incompatible with the energy accumulated by recursively nested spiky blocks.
2. **Bounded crossing depth:** a cyclotomic theorem that one divisor-sum edge can cross only $O(1)$ selected potential level cuts, while the left side of the cut inequalities accumulates at every level.
3. **Potential regularity:** a lower bound for $\overline F_U/F_U$ on at least one sufficiently large Euler-free block, turning (5) into a genuine Cheeger bound, followed by a Poisson-equation contradiction.

The second route is closest to the intended elegant proof. It asks for a higher-order rigidity statement about the same edge participating in several nested cancellation obstructions. That is narrower than a general spectral theorem and directly exposes where cyclotomic order or reciprocal reflection must enter.

## 5. Verification qualifications

- Equations (1)–(6) are short algebraic deductions from exact valuation balance, stationarity definitions and the assumed cut inequality.
- The general cubic cut inequality is open.
- The energy identity in Section 3 is an additional assumption.
- No odd-perfect-number nonexistence, formal verification or originality claim is made.
