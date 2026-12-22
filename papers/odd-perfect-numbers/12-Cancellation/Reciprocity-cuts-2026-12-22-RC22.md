# A reciprocity obstruction and a count of shared targets by order

RC22 · 22 December 2026 · Jacob A. Sussman’s odd-perfect-number project · AI-assisted draft for independent review

**Results.** In a hypothetical odd perfect number with just one shared target, a regular prime $r$, the length $a_r+1$ must be prime. This removes the last composite alternative in [UL21](Paired-layers-2026-12-22-UL21.md). Independently, with any number of shared targets, there must be a shared target receiving a multiplicative order greater than two. In particular the shared targets cannot all be Fermat primes, even if the Euler prime has a unique supplier. The proofs have no size cutoff. They use earlier deductions and published theorems as specified below. Neither general nonexistence nor novelty nor formal verification is claimed.

## 1. Definitions and inputs

Write $N=\prod_{x\in S} x^{a_x}$ and $n_x=a_x+1$. Let $G_n(x)=1+x+\cdots+x^{n-1}$. Euler's form gives a prime $q\equiv a_q\equiv1\bmod4$, with the other primes called regular and their exponents even. For odd primes $z$ set

$$
e_{xz}=v_z(G_{n_x}(x)),\qquad \sum_x e_{xz}=a_z .
$$

Here $a_z=0$ off $S$. An incidence $x\to z$ means $e_{xz}>0$. Let $H$ be the targets with at least two different suppliers. A child is a target with a unique supplier, attached to that supplier. Its full prime power is supplied by one row.

In sections 2–3 take $H=\{r\}$ with $r$ regular. Here are the precise inputs from [LS19, sections 1–3](Leaf-spacing-2026-12-22-LS19.md) and [UL21, section 3](Paired-layers-2026-12-22-UL21.md).

* $q$ is a child of $r$, $a_q=1$, and $(q+1)/2$ is the nonempty product of the full components of its children.
* Each ordinary prime $w$ (other than $q,r$) has prime length $D=n_w$ dividing $r-1$. With $s=v_2(r-1)$ one has
$$
G_D(w)=r^{c_w}Y_w^2,\qquad c_w>0\ \text{odd},\qquad
v_2(D-1)+v_2(w+1)-1=s.
$$
* If $n_r$ is composite then $n_r=P^2$ for a prime $P\equiv1\bmod4$, $r=P^2+P+1$ and $s=1$.

Those reductions use the square case of [Nagell–Ljunggren, Theorem NL(i) in Bugeaud and Mihăilescu](https://journals.msp.org/mscand/article/download/659/658) and [Zhu, Le and Togbé, Lemma 2.7](https://doi.org/10.1017/S000497271200010X). No numerical sieve from LS19 is needed. The last input uses the exact child $P^2$, whose length is 3, hence $r\mid P^2+P+1$ and $r\equiv1\bmod P$. The cofactor is also $1\bmod P$, forcing equality.

## 2. An empty set of compatible child lengths

For any odd prime $L\ne r$ and ordinary base $w\equiv1\bmod L$, the row gives

$$
D\equiv r^{c_w}Y_w^2\pmod L .
$$

If $D\ne L$, this forces the Legendre symbols $(D/L)=(r/L)$. This uses one common modulus for the label of the incoming edge and the entire outgoing product. All ordinary child powers are squares, irrespective of their number or sizes.

**Theorem 1.** $n_r$ is prime.

Suppose instead that the composite alternative holds. Every ordinary length $D$ is $3\bmod4$ by $s=1$. Since $D\mid P(P+1)$ and $P\equiv1\bmod4$, one has $D\ne P$ and $D\mid P+1$. Quadratic reciprocity gives

$$
\left(\frac{D}{P}\right)=\left(\frac{P}{D}\right)
=\left(\frac{-1}{D}\right)=-1.
$$

But $r\equiv1\bmod P$, so the preceding row test gives $(D/P)=1$ for every ordinary $w\equiv1\bmod P$. **There can be no such ordinary prime anywhere in the support.**

The root row forces such a prime. Split it as

$$
G_{P^2}(r)=P^2 U V,\quad U=G_P(r)/P,\quad V=G_P(r^P)/P .
$$

Both integers exceed one. Each is prime to $P$ by lifting from $r\equiv1\bmod P$. For a prime dividing $U$ the order of $r$ is $P$, and for one dividing $V$ the order is $P^2$. Indeed the order divides the indicated power and the smaller order would make the geometric sum congruent to $P$ at the prime. Consequently their supports are disjoint and all their primes are $1\bmod P$. Neither contains $r$. At most one contains $q$. The other must contain an ordinary prime, a contradiction.

This eliminates the configuration by compatibility with the next row. It does not classify the square values of either normalized polynomial in isolation.

## 3. What survives in the prime case

Put $A=n_r$, now prime. We have $q>r$ since any child $w$ of $q$ has $w^{a_w}>(2/3)r$ by its row and $G_{n_w}(w)/w^{a_w}<3/2$. If $A\mid r-1$ then $v_A(G_A(r))=1$, forcing $A=q$ because the root row is $q$ times a square. This is impossible since $q>r$. Thus $A\nmid r-1$.

Every root child has order $A$ for the base $r$, since a factor of order one would be $A\mid r-1$. In particular, if $A\ne r$, all ordinary root children have lengths in the same class

$$
\{D\text{ prime}: D\mid r-1,\ (D/A)=(r/A)\}.
$$

If $A=r$, every root child is $1\bmod r$. An ordinary one would have $r\mid G_D(w)$ and hence $r\mid D$, impossible. So the only child would be $q$ and $G_r(r)=q$. Here $r\equiv15\bmod16$ is necessary. Indeed each ordinary component $w^{D-1}$ has $v_2(w^{D-1}-1)=s+v_2(w-1)$ by section 1 and lifting. Therefore $v_2(q-1)\ge s+2$ from the children of $q$, whereas $G_r(r)-1=rG_{r-1}(r)$ gives $v_2(q-1)=s+v_2(r+1)-1$. This forces $s=1$, so all ordinary $w$ are $1\bmod4$ by the dyadic identity in section 1. Repeating the child bound now gives $v_2(q-1)\ge4$, proving the claim.

For an ordinary parent of length $L$, every child $w$ is $1\bmod L$ by order, as an order-one factor $L$ would have valuation one and cannot be a regular child. Its length $D$ cannot be $L$, since otherwise $v_L(G_L(w))=1$ whereas $L\ne r$ and the remaining product is square. Thus $(D/L)=1$. When $s=1$, reciprocity forbids the reversed transition between the same two labels anywhere else in the tree. Longer cycles of labels are not excluded. These tests do not yet force the set of prime-case child labels to be empty.

## 4. A simultaneous count for arbitrary shared sets

Call an incidence active if $\operatorname{ord}_z(x)>2$. Write $i_z$ for the number of active suppliers of $z$, $h=|H|$, $m=n_q/2$ (odd), and $\tau$ for the divisor count. Define

$$
E=\sum_{x\ne q}(\tau(n_x)-2)+2(\tau(m)-1).
$$

Let $B$ count targets outside $H$ with no active incidence. These include any uniquely supplied Fermat prime, since $4\nmid n_x$ for every row. Then

$$
\boxed{\displaystyle\sum_{z\in H}i_z\ \ge\ h-1+B+E.} \tag{1}
$$

**Proof.** Every $d>2$ dividing $n_x$ requires a prime of order exactly $d$ in $G_{n_x}(x)$. This is the odd-base instance of the primitive divisor theorem. Here is a short justification. Write $\Phi_d$ for the cyclotomic polynomial. Since $4\nmid d$ and $d>2$, $\Phi_d(x)$ is odd for odd $x$ (for odd $u>1$, $\Phi_u(x)$ divides the odd $G_u(x)$ and $\Phi_{2u}(x)=\Phi_u(-x)$). For an odd prime $\ell\mid\Phi_d(x)$, let $f=\operatorname{ord}_\ell(x)$. Lifting gives $v_\ell(x^{fk}-1)=v_\ell(x^f-1)+v_\ell(k)$. In the cyclotomic product only multiples of $f$ contribute. Subtracting proper-divisor contributions, or applying Möbius inversion in $k$, shows that if $d\ne f$ then $d=f\ell^j$, $j\ge1$, and the valuation is one. Such an $\ell$ can only be the largest prime divisor of $d$, because $f\mid\ell-1$. But the product over primitive complex roots gives $\Phi_d(x)>2^{\varphi(d)}$ for $x\ge3$, greater than that largest prime $p$ since $\varphi(d)\ge p-1$ and $p\ge3$. Hence a prime of order $d$ exists.

Different orders in a fixed row require different targets. A regular row therefore has at least $\tau(n_x)-1$ active incidences. The Euler row has at least $2\tau(m)-2$. This totals at least $|S|-1+E$. Exactly $|S|-h-B$ active incidences arrive outside $H$, proving (1).

**Consequence.** Some shared target must receive an active incidence. To see that $H$ is nonempty, if all targets have a single supplier then every row has exactly one output since each has an odd prime output and there are $|S|$ incidences. A regular source not supplying $q$ then has square output, necessarily $3^4\mapsto11^2$ by Theorem NL. But the resulting row at 11 has outputs 7 and 19. Such a source exists because at most two odd prime factors would give abundancy at most $(3/2)(5/4)<2$. Now (1) suffices if $h\ge2$. If $h=1$ the shared prime cannot be $q$ by [ES20](Euler-split-2026-12-22-ES20.md), and an ordinary prime $w$ exists. Its order at $r$ is its prime length $D$ because $r\mid G_D(w)$ and $D\mid r-1$, which excludes order one.

In particular **the shared set cannot consist entirely of Fermat primes**, regardless of whether the Euler prime is shared. For $h\ge2$ this conclusion uses only the incidence count, with no Diophantine classification. A target with $z-1$ a power of two has no possible active incidence. The lower bound is on incidences, so multiple active rows could still use one shared prime.

**Mixed families.** Let $J$ consist of the shared primes whose predecessor has an odd prime factor. Since $i_z\le a_z$, equation (1) forces
$$
|H\setminus J|+B+E\le 1+\sum_{z\in J}(a_z-1).
$$
For example, with a single non-Fermat shared prime of exponent two there can be at most two shared Fermat primes. At equality every regular length is prime, the Euler exponent is one, and every unique target receives an active order. The non-Fermat shared prime then has two different active suppliers and no residual capacity. These implications hold irrespective of the exponents at the Fermat targets.

## 5. Joint capacity and the remaining gap

For $z\in H$, reserve the exact cost of inactive incidences and the lifting terms of active ones. Define

$$
b_z=a_z-\sum_{x\to z\ {\rm inactive}}e_{xz}
-\sum_{x\to z\ {\rm active}}v_z(n_x).
$$

For active order $d$ one has $e_{xz}=v_z(x^d-1)+v_z(n_x)$ by lifting, so $i_z\le b_z$. For **any** set $T$ of orders greater than two let $K_T(z)$ count sources $x\ne z$ for which some $d\in T$ divides both $n_x$ and $z-1$. Put $b_z=i_z$ for unique targets for this count. Then

$$
\sum_{x\in S}\#\{d\in T:d\mid n_x\}
\le\sum_{z\in S}\min(b_z,K_T(z)).
$$

Choose one witness for each order in each row. A source cannot fill two orders at the same target. The common capacity on the right must be charged once even if several different orders fit there. Separate tests can lose this constraint. For example $G_3(439)=3\cdot31^2\cdot67$ and $G_5(47)=11\cdot31\cdot14621$. The orders at 31 are 3 and 5. A hypothetical remaining budget of two passes either row alone and a count of two links. Exact valuations give three and reject the pair. This is a local test, not an odd perfect number.

The transfer from nested restrictions uses a common set of attainable prime labels, first intersecting a parent's output with a child's possible lengths and then counting the resources available to a union of orders. No rank theorem over a field is needed. The first intersection uses a single quadratic character after full child assignments. The second count can be evaluated for fixed $T$ using one counter per target plus the exact local valuations. Testing every subset of a finite order list by enumeration is exponential in that list. Neither the count nor its proof assumes a polynomial search or a limit on the number of primes. The unresolved obstacle is that a shared target with large exponent may still absorb many rows. No global bound on the product of such primes or proof of nonexistence follows.
