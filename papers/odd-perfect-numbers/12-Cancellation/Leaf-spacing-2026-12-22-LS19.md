# Spacing of terminal prime powers in the single-supplier forest

LS19 · 22 December 2026 · Jacob A. Sussman’s odd-perfect-number project · AI-assisted mathematical draft for independent review

## Conclusions

Suppose an odd perfect number has exactly one prime $r$ receiving contributions from more than one divisor sum, and $r$ is regular (different from the Euler prime). Then

1. **$r-1$ has at least two distinct odd prime divisors.** In particular no safe prime can play this role. This part has no numerical cutoff.
2. **$r>10\,000$**, by the argument below with an exact finite residue calculation. The calculation has no upper bound on component exponents or on the other primes.

These conclusions concern a specific shared prime. They give no such lower bound for the least prime of an arbitrary odd perfect number. They rely on two published Diophantine classifications specified below. No priority or formal verification is claimed. The general problem is open.

## 1. Exact single-root identities

Use the notation of [DC18](Dyadic-component-cuts-2026-12-22-DC18.md) and [SR6](Single-regular-root-forces-Euler-exponent-one-2026-12-22-SR6.md). Put $m_x=x^{a_x}$, $n_x=a_x+1$, $G_n(x)=1+x+\cdots+x^{n-1}$. Let $q$ be the Euler prime, $q\equiv a_q\equiv1\bmod4$. All other exponents are positive even. Draw the edge from the unique supplier of each target other than $r$ to that target. The graph is a rooted tree: a cycle would miss $r$ and give an integer strictly between one and two by multiplying $\sigma(m_x)/m_x$ around it. Write $C(x)$ for the children. Perfection gives

$$
G_{n_x}(x)=2^{[x=q]}r^{c_x}\prod_{u\in C(x)}m_u,\qquad
c_x=v_r(G_{n_x}(x)),\qquad \sum_x c_x=a_r,\quad c_r=0 .
$$

Two classical inputs are used.

* [Bugeaud and Mihăilescu, Theorem NL](https://journals.msp.org/mscand/article/download/659/658), square case: for odd $x,n>1$, the only square $G_n(x)$ is $G_5(3)=11^2$.
* [Zhu, Le and Togbé, Lemma 2.7](https://doi.org/10.1017/S000497271200010X): for $X,Y>1$, $k>2$, $X^k+1=2Y^2$ requires $(X,Y,k)=(23,78,3)$.

For clarity here are the reductions. If $q$ is not a child of $r$, the root row is square, forcing $r=3$ with only child $11^2$. Its output $7\cdot19$ is impossible since neither factor is Euler and neither is the root. Thus $q$ is a child of $r$. If $a_q=2m-1>1$, then $m\ge3$ is odd and
$G_{2m}(q)/2=G_m(q)(q^m+1)/2$. The two factors are coprime since $G_m(q)$ is odd and divides $q^m-1$. Only $r$ may have odd valuation in the product. The first factor is nonsquare by NL, so the second is square, impossible by Lemma 2.7. Hence $a_q=1$.

Call a regular vertex other than $r$ an ordinary vertex. Every ordinary row is $r^{c_w}$ times a square, so $c_w$ is positive odd except possibly at $3^4$. If $3^4$ occurs as an ordinary vertex, its output $11^2$ forces $r=11$, as otherwise the full child $11^2$ gives the impossible pair $7,19$ (neither is Euler, and at most one is the root). Then $c_3=2$. In particular **every ordinary vertex pays $r$**. Its order modulo $r$ divides its odd length. The root row modulo $r$ therefore puts $q$ in the odd-order subgroup as well. Thus $q\ne-1\bmod r$ and

$$
(q+1)/2=\prod_{u\in C(q)}m_u
$$

is an odd square. Consequently $q\ge17$ and $q$ has a child.

No ordinary $w$ is $1\bmod r$. Otherwise $r\mid n_w$, and $G_r(w)/r>1$ is prime to $r$ by lifting. Every prime divisor of this quotient has order $r$ for the base $w$, hence is a child $1\bmod r$. Iteration contradicts finiteness. This is a restriction on all descendants, not just on leaves.

## 2. What a row must pass to its children

Write $s=v_2(r-1)$. By induction from the leaves, every ordinary $m_w$ is $1\bmod 2^{s+1}$: the row is $1\bmod2^s$ and
$(w-1)(G_{n_w}(w)-1)=w(m_w-1)$. For a nonexceptional ordinary vertex the exponent $c_w$ is odd, so the row minus one has valuation exactly $s$. By the even-exponent lifting formula,

$$
v_2(n_w-1)+v_2(w+1)-1=s. \tag{1}
$$

In particular if $s=1$ these vertices are $1\bmod4$.

**Length lemma.** Every nonexceptional ordinary vertex has either prime length $L\mid r-1$ or length $P^{2e}$ with $P$ an odd prime dividing both $w-1$ and $r-1$. In the second case $s\ge3$ and there is a child $h\equiv1\bmod P$.

Here is the detail extending the [CK7](Composite-square-kernel-exponent-collapse-2026-12-22-CK7.md) argument to an odd return exponent. For prime length the order of $w$ modulo $r$ is nontrivial, so it equals $L$. For composite length take its largest prime divisor $P$ and split the row as $G_P(w)G_{n_w/P}(w^P)$. The gcd is $\gcd(G_P(w),n_w/P)$: modulo the first factor, $w^P=1$. Every prime dividing the first factor except possibly $P$ is larger than $P$ by order. If the gcd is one, one factor is square. NL leaves only $w=3,P=5$. In this case $11^2$ occurs in full, since 11 cannot divide $n_w/P$. For $r=11$ this contradicts odd $c_w$; otherwise the child $11^2$ gives the impossible pair from section 1. Thus $P^2\mid n_w$ and $P\mid w-1$.

Write $n_w=P^k d$ with $P\nmid d$. If $d>1$, splitting as $G_d(w)G_{P^k}(w^d)$ gives coprime factors since $G_d(w)\equiv d\bmod P$. Neither can be square by NL, since $P\mid w-1$ excludes $w=3$. Thus $d=1$. Now $P\ne r$ by the nontrivial order condition. Lifting gives $v_P(G_{n_w}(w))=k$, even because $P$ is a regular child. The order at $r$ is a nontrivial power of $P$, so $P\mid r-1$. Also $8\mid n_w-1$, forcing $s\ge3$. Each normalized factor $G_P(w^{P^{j-1}})/P$ for $1\le j\le k$ exceeds one, is prime to $P$, and has only primes of order $P^j$ for the base $w$. At most one contains $r$, giving the asserted child in another factor.

For prime length $L$, every child $h$ is $1\bmod L$. Indeed a possible factor $L$ would occur with valuation one and is neither $r$ nor an allowable regular component. Every other factor has order $L$. Thus **a nonexceptional ordinary leaf has prime length** and satisfies

$$
G_D(h)=r^c,\qquad D\mid r-1\text{ prime},\quad c>0\text{ odd}. \tag{2}
$$

The exceptional case $r=11$ is now immediate. A nonexceptional ordinary vertex would have prime length 5, contrary to (1) at $s=1$. The required child of $q$ can only be $3^4$, giving $q=161=7\cdot23$. Henceforth no exception remains.

## 3. Two constraints on the same terminal vertex

**Parent test.** If there is any ordinary nonleaf, take one of greatest depth. The length lemma gives a child $h$ and an odd prime $L\mid r-1$ with $h\equiv1\bmod L$. This child is a leaf. Its equation (2) modulo $L$ gives

$$
D\equiv1\bmod L. \tag{3}
$$

Thus two different odd prime divisors of $r-1$ are necessary for an ordinary nonleaf.

**Spacing test.** Take two distinct leaves $h<k$ of the same length $D$. Their return exponents increase strictly by (2). Both have order $D$ modulo $r$, so $k\equiv h^j\bmod r$ for some $1\le j<D$. The two residues solve $X^D=1\bmod r^c$, where $r^c=G_D(h)$. They agree modulo $r^c$: the divided difference of their $D$th powers reduces to $Dk^{D-1}\ne0\bmod r$. Since $h^j<r^c$ and $k$ cannot equal $h^j$ by distinct primality,

$$
\boxed{k\ge r^c+h^j>h^{D-1}\ge h^2.} \tag{4}
$$

This is independent of the number of leaves, their sizes and all return multiplicities. It uses the actual prime-power return, not just its square class.

For a fixed length let the smallest leaf be at least $m$, and set $B=\max(r,m^2)$. By (4) the remaining leaves are at least $B,B^2,B^4,\ldots$. The sum of $1/(h-1)$ over these remaining leaves is at most
$\sum_{j\ge1}1/(B^j-1)\le B/(B-1)^2\le1/(B-2)$.
Since $\prod(1-u_i)\ge1-\sum u_i$ for $0\le u_i\le1$, all leaves of one length together contribute to $\sigma(N)/N$ at most

$$
A(m,B)=\frac m{m-1}\frac{B-2}{B-3}. \tag{5}
$$

We used $\sigma(h^a)/h^a<h/(h-1)$ and bounded the tail with $u_i=1/h_i$.

**Unbounded conclusion.** If $r-1$ has at most one distinct odd prime divisor, there are no ordinary nonleaves and at most one leaf length. For $r=3,5$ there is no length at all. For $r=7$ use $m=5$ by (1), and for $r\ge13$ use $m=3$. Including the root and Euler factors gives respectively
$(7/6)(17/16)A(5,25)$ and $(13/12)(17/16)A(3,13)$ as upper bounds, both below 2. This proves conclusion 1.

## 4. A finite certificate with no exponent cutoff

For each odd prime $r<10000$ retain odd primes $D\mid r-1$ satisfying $v_2(D-1)\le s$ by (1). When $r\equiv2\bmod3$ also require $D\equiv2\bmod3$: otherwise $G_D(h)$ cannot be $-1\bmod3$ (the only possible base residue is 1). For each auxiliary odd prime $p\le6000$ different from $r$ with $p-1\mid720720$, require

$$
r^c\bmod p\ \in\ \{G_D(x)\bmod p:0\le x<p\}.
$$

The same odd $c$ must work everywhere. It suffices to check its classes modulo 720720 by Fermat's theorem. The bases may vary independently in this relaxation, so exclusion is sound and survival is inconclusive.

Run `python3 -B verify_LS19_20261222.py` with Python 3.10+ and assertions enabled, standard library only. One pass lifts compatible residues by successive least common multiples and uses the geometric quotient. Another uses full-period bit masks, a separate prime enumeration and division-free doubling. They agree for the 1,228 roots. The [log](Leaf-spacing-2026-12-22-LS19.log) lists all 42 remaining candidate roots and leaf lengths. Only 43 has two lengths. Testing (3) gives exactly these possible bottom links:

| $r$ | $L$ | $D$ |
|---|---:|---:|
| 43, 127, 547, 1093 | 3 | 7 |
| 5021 | 5 | 251 |

The direct tests allow genuine single-row solutions such as $G_3(5)=31$. Equation (5) is what makes arbitrarily many locally admissible rows manageable. All roots outside the table are handled by the one-length argument in section 3, even when $r-1$ has several odd prime divisors.

## 5. A second pass through the parent constraint

In the five table cases $s\le2$, so every ordinary length is prime. Every ordinary vertex of height one (all children leaves, at least one child) has length $L$ and all its children have length $D$ in the indicated row, since each must pass (3).

Suppose an ordinary vertex of height two exists. Its length $T$ divides $r-1$ and $v_2(T-1)\le s$. A height-one child $w$ is $1\bmod T$. Reducing its row modulo $T$ yields

$$
L\equiv\left(\prod_{h\in C(w)} h\right)^{D-1}\pmod T .
$$

If $T=L$, the right side is 1 since all those children are $1\bmod L$. For the first four roots the other possibilities are $T=7$ and, for 1093 only, $T=13$. Sixth powers there are 0 or 1, or additionally $-1$ at 13, never 3. For 5021 the other possibility is 251 and a 250th power is 0 or 1, never 5. Hence there are no ordinary vertices of height two or greater.

Assign to each height-one vertex $w$ one child $h$. Assignments are distinct by unique supply. Now $G_L(w)\ge r h^{D-1}$ but $G_L(w)<2w^{L-1}$, and $D-1\ge3(L-1)$. Thus $w>h^3$ and the sum of $1/(w-1)$ over all such parents is at most
$[1/(m-1)+1/(B-2)]/m^2$ by (4) for the single assigned length. Their collective abundancy is bounded by

$$
C(m,B)=\left(1-\frac{1/(m-1)+1/(B-2)}{m^2}\right)^{-1}.
$$

For $43,127,547$ we have $s=1$, hence $m=5$. Even allowing two lengths, the total is below
$(43/42)(17/16)A(5,25)^2 C(5,25)<2$.
For 1093 and 5021 there is one length and the bound is
$(1093/1092)(17/16)A(3,1093) C(3,1093)<2$.
All comparisons are checked over exact fractions. This proves conclusion 2 subject to the finite computation and the cited inputs.

## 6. Transfer and remaining gap

The method follows the shared-input question in [SharedPlanes](../../recursive-atg/SharedPlanes.pdf) and the sequential compatibility test in [Strategies in sequence](../../geometry-of-representations/Strategies-in-sequence.pdf). Intersect return exponents before discarding the local bases. Then retain terminal lengths for a second and third row test. The spacing argument controls the combined cost independently of branching for each length. The finite mask takes 720720 bits per active test plus working storage, not a bound on the space for unrestricted depths. No tensor or complexity conjecture is assumed.

The number of distinct terminal lengths and the possible parent transitions remain uncontrolled for arbitrary $r$. With several shared targets a leaf can return a product of prime powers. The single-modulus spacing proof does not then follow, since exponent profiles need not be nested. A next question is whether incomparable profiles can be bounded collectively. This is not a proof of general nonexistence.
