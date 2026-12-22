# Strict capacity for one shared prime of exponent two and Fermat primes

FC23 · 22 December 2026 · Jacob A. Sussman’s odd-perfect-number project · AI-assisted draft for independent review

## Result

For an odd perfect number, call a prime **shared** when it divides the divisor sums of at least two different exact prime-power components. Separate the shared primes into $F$, those with $f-1$ a power of two, and $M$, the others. The former are Fermat primes.

**Theorem.** If $M=\{r\}$ and $r$ occurs to exponent two, then $|F|\le1$.

[RC22, section 4](Reciprocity-cuts-2026-12-22-RC22.md) gave $|F|\le2$. We exclude equality without any bound on the sizes, exponents or number of the other prime factors of the odd perfect number. A second result below gives a necessary condition for equality in the analogous count when $M$ has arbitrary cardinality. The only external Diophantine input is the square case of Nagell–Ljunggren. There is no novelty or formal verification claim. The general problem remains open.

## 1. What equality costs

Let $S$ be the prime support, $q$ the Euler prime, $a_x$ the exponent of $x$, and $n_x=a_x+1$. Thus $q\equiv a_q\equiv1\bmod4$ and other exponents are positive even. Put $G_n(x)=1+x+\cdots+x^{n-1}$. An edge $x\to z$ means $z$ is an odd prime with $e_{xz}=v_z(G_{n_x}(x))>0$. Perfection gives $\sum_x e_{xz}=a_z$ and no outside targets. An edge is active when the order of $x$ modulo $z$ exceeds two. Only non-Fermat targets can receive active edges since $4\nmid n_x$.

Write $H=F\cup M$. As in RC22, every $d>2$ dividing $n_x$ requires a different active target in that row, of order $d$. For completeness, each odd prime $\ell$ in the cyclotomic factor $\Phi_d(x)$ whose order $b$ is smaller than $d$ requires $d=b\ell^j$, $j\ge1$, and occurs there just once. This follows by subtracting proper divisor contributions in $v_\ell(x^{bk}-1)=v_\ell(x^b-1)+v_\ell(k)$. Such a prime must be the largest prime of $d$. The factor is odd since $4\nmid d$ and $d>2$ (use $\Phi_{2u}(x)=\Phi_u(-x)$ for odd $u>1$). Its complex root product exceeds $2^{\varphi(d)}$, greater than the largest prime of $d$. It must contain an order-$d$ prime.

Let $i_z$ count active suppliers. For $m=n_q/2$ odd, counting required edges on the left and available slots on the right gives

$$
|S|-1+\sum_{x\ne q}(\tau(n_x)-2)+2(\tau(m)-1)
\le \sum_{z\in S} i_z
\le |S|-|H|+\sum_{z\in M}a_z .
$$

Here $\tau$ counts divisors. Suppose the two ends coincide even after dropping the nonnegative excess terms, that is,

$$
|F|=1+\sum_{z\in M}(a_z-1). \tag{1}
$$

Every inequality must be sharp. Thus

* $a_q=1$, so $q$ is unshared. Every regular source has odd prime length and exactly one active output.
* Every unshared target receives an active edge. At every $z\in M$, $i_z=a_z$, so all input is active and every contribution is **exactly one**.
* Only $F$ can receive inactive edges. In particular $(q+1)/2>1$ has all its factors in $F$, since the Euler row has length two.

For a regular row of prime length $L$, an inactive target must have order one, hence must equal $L$, with valuation one by lifting. In particular the row has the form $L^\epsilon y^b$ for its single active prime $y$, with $\epsilon\in\{0,1\}$. If $y$ is unshared then $b=a_y$.

## 2. The residue needed at the end of a path

Let $g$ be the **least** prime factor of $(q+1)/2$. As all its prime factors belong to $F$, all are $1\bmod(g-1)$. Therefore

$$
2(g-1)\mid q-1,\qquad q\equiv-1\pmod g . \tag{2}
$$

For a Fermat prime $f$ and odd $L>1$, let $x_0=G_L(f)$. Then $x_0\equiv1\bmod3$, whether $f=3$ or $f\equiv-1\bmod3$. Define

$$
T(x)=(x^2+x+1)/3,\qquad x_{j+1}=T(x_j).
$$

These are odd integers $1\bmod3$, since $T(1+3k)=1+3k+3k^2$. The identity $3(T(x)-1)=(x-1)(x+2)$ preserves $v_2(x-1)$ for odd $x$. Lifting gives

$$
v_2(x_j-1)=v_2(x_0-1)=v_2(L-1)+v_2(f+1)-1\le v_2(L-1)+1 .
$$

Here $v_2(f+1)=2$ at 3 and is one otherwise.

**No $x_j$ equals $q$.** Indeed if $x_j=q$, equation (2) forces $g-1\mid L-1$ because $g-1$ is a power of two. If $g=f$ then $G_L(f)\equiv1\bmod g$ directly. Otherwise $f\not\equiv1\bmod g$ since $f-1$ is a power of two. Fermat's little theorem gives $f^L\equiv f\bmod g$, so again $x_0\equiv1\bmod g$. This residue persists under $T$ for $g\ne3$, and all terms are already $1\bmod3$. This contradicts (2).

The depth-independent test uses just the valuation of $x-1$ at two and its residue modulo one distinguished prime. The prime itself depends on the Euler row. There is no product of uncontrolled shared primes in the test.

## 3. Where a Fermat source can go

Assume (1). Each $f\in F$ is regular. It has no inactive output because no odd prime divides $f-1$. Its row $G_L(f)$ is therefore a power of one active prime. By section 2 it cannot be $q$. If the recipient were unshared and regular then this row would be a square.

We use [Bugeaud and Mihăilescu, Theorem NL(i), pp. 177–178](https://journals.msp.org/mscand/article/download/659/658). The only odd-base odd-length square exception is $G_5(3)=11^2$. If this supplies an unshared 11 then the next row $G_3(11)=7\cdot19$ has two active targets, contrary to equality. If 11 is shared its input cannot have valuation two from one source under (1). Thus in every case

$$
G_{n_f}(f)=r_f,\qquad r_f\in M,\qquad r_f\equiv1\bmod3 . \tag{3}
$$

The equality here is an integer equality, since the target must take a single unit from this supplier. Several Fermat sources might initially be assigned the same target.

## 4. Composing the two rows resolves the equality case

Suppose $M=\{r\}$, $a_r=2$ and $|F|=2$. Then (1) holds. By (3) $r\equiv1\bmod3$. The row $G_3(r)$ has valuation exactly one at 3 and this edge is inactive. Therefore $3\in F$. Apply (3) again, this time at 3 itself. For $L=n_3$ we get

$$
r=G_L(3)=\frac{3^L-1}{2},\qquad
\frac{G_3(r)}{3}=T(r)=\frac{3^{2L-1}+1}{4}. \tag{4}
$$

The last integer is a power of one active prime. It cannot supply $r$ itself or any Fermat prime, and section 2 excludes $q$. Hence it must be a full unshared regular component and therefore a square.

But if $T(r)=Y^2$, then

$$
(2Y-1)(2Y+1)=3^{2L-1}.
$$

The two odd factors are coprime. The smaller must be one, forcing $Y=1$ and $L=1$, impossible. Equivalently $4T(r)$ lies one above the odd power of 3, and the gap to the next even square cannot be one here. This proves the theorem. No estimates on the subsequent tree are required.

**Why retain the incoming row?** The equation $T(x)=Y^2$ by itself admits $T(313)=181^2$. The incoming equation at 3 removes all of these possibilities at once. A check based on the normalized square condition alone loses the critical constraint.

## 5. Arbitrarily many shared targets of exponent two

Suppose (1) holds and every member of the nonempty set $M$ has exponent two. Then $|F|=|M|+1$. Equation (3) forces $3\in F$ as above. Starting with any $f\in F$, follow the unique active edge to $x_0$ and continue while the bases are in $M$. The outputs after removing the factor 3 are precisely $x_{j+1}=T(x_j)$. A step to another shared target must have exponent one in that row. As $T(x)-x=(x-1)^2/3>0$, the traversal must leave the finite set $M$. It cannot leave at $q$ by section 2. Thus for some $1\le j\le |M|$, $x_j$ must be a square, specifically the full component of a regular unshared prime. At $f=3$, equation (4) excludes $j=1$. In particular two distinct members of $M$ must be reached on that path.

This suggests a focused arithmetic question. Can an odd prime length $L$ yield a square at step $j\ge2$ from $G_L(3)$, with every preceding term prime? A negative answer would exclude (1) whenever all the shared non-Fermat exponents are two. A residue test using only fixed odd auxiliary moduli coprime to 3 cannot by itself settle the unrestricted square question for arbitrary odd lengths. Taking $L=1$ modulo their unit-group orders makes $G_L(3)$ congruent to 1 at all those moduli, a fixed point of $T$. This observation does not ensure the intermediate terms are prime.

The actual traversal follows at most one successor per row. The valuation and residue test is uniform in the number of steps, whereas retaining exact iterates without a size bound can double the bit length at each step. We have no bound excluding all later squares. Cases with slack in (1), including $|F|=1$ and one exponent-two member of $M$, remain open here. No proof of general nonexistence, priority claim or formal verification is asserted.

## 6. Reproduction

Run `python3 -B verify_FC23_20261222.py` using Python 3.10+ with assertions enabled and compare stdout to the [log](Fermat-capacity-2026-12-22-FC23.log). The finite checks cover five Fermat bases, 65 odd lengths per base, five iterations per start, the first-step identity at 3, small factorizations, and the standalone square example. The prime inputs and intermediate primality are not assumed in the iteration checks. The proof does not use the finite ranges.
