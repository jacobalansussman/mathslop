# A one-bit obstruction to complete prime-power cancellation

DC18 · 22 December 2026 · Jacob A. Sussman’s odd-perfect-number project · AI-assisted draft for independent review

## Main consequence

Suppose an odd perfect number has exactly one prime $r$ supplied by more than one divisor sum, and $r$ is regular (not the Euler prime). Write $a_r$ for its exponent. Then

$$
\boxed{a_r+1=P^k,\quad P\mid r-1,\quad P\equiv3\pmod4,\quad k\ge2
\quad\text{is impossible}.}
$$

This follows without a search, a square classification or any assertion about rational points. In particular the entire $P=11$ branch of [CK7](Composite-square-kernel-exponent-collapse-2026-12-22-CK7.md) disappears under its original forest hypotheses. The auxiliary equation $\Phi_{11}(t)=11y^2$ from [PS16](P11-positive-conjugates-2026-12-22-PS16.md) and [JR17](P11-joint-residues-2026-12-22-JR17.md) remains open on its own. The extra input is how its factors must be spent in an odd perfect number.

The proof gives a restriction for multiple shared primes too. The last section uses additional classical inputs for a separate return constraint. There is no formal verification, priority claim or general nonexistence conclusion.

## 1. Which information must survive?

The question from [What must survive the next operation?](../../geometry-of-representations/What-must-survive.pdf) is whether two objects with the same stored summary always give the same answer to the next test. Here a block may be a square, yet be impossible as a product of complete child components. The missing datum for the test below is just one bit, provided the block is already 1 modulo $2^s$. We also need a separate, exact check that no prime power has been split.

The cut idea from [Compression and lower bounds from the same cuts](../../endbit/EndBit-duality.pdf) is used as a design principle. We derive the arithmetic identity below directly. No tensor-rank estimate or complexity-class assumption is imported.

## 2. The tree and the invariant

Write $N=\prod_{x\in S}m_x$ with $m_x=x^{a_x}$. Let $q$ denote the Euler prime, so $a_q$ is odd and all other exponents are even. For odd primes $h$ define $e_{xh}=v_h(\sigma(m_x))$. Perfection says $\sum_x e_{xh}=a_h$, with absent exponents zero. Let $H$ consist of targets with at least two positive entries. Assume $H$ is nonempty. As in [SF5](Shared-supply-2026-12-21-SF5.md), draw an edge from a supplier to its uniquely supplied targets, and write $C(x)$ for its children. Thus

$$
\sigma(m_x)=2^{[x=q]}\prod_{h\in H} h^{e_{xh}}\prod_{u\in C(x)}m_u .
$$

The edges form a forest rooted at $H$. A directed cycle misses $H$, and the product of $\sigma(m_x)/m_x$ along it would be integral, strictly above one and strictly below two by multiplicativity. Every vertex outside $H$ has exactly one parent.

Define $s=\min_{h\in H}v_2(h-1)$, $H_s=\{h\in H:v_2(h-1)=s\}$. Call a subtree regular if it does not contain $q$. For **every vertex $w$ of a regular subtree**,

$$
v_2(m_w-1)\ \ge\ s+v_2(w-1)\ \ge\ s+1. \tag{1}
$$

Indeed the geometric sum gives the exact identity

$$
(w-1)(\sigma(m_w)-1)=w(m_w-1).
$$

At a leaf, the residual product is 1 modulo $2^s$. Inductively all child components are 1 modulo $2^{s+1}$, so the same conclusion holds for the full row. The identity proves (1). The estimate has no loss for branching, mixed exponents or depth. If $a_q=1$, then $q+1=2\prod_h h^{e_{qh}}\prod_{u\in C(q)}m_u$, so $q\equiv1\bmod 2^{s+1}$ as well. In this case all regular vertices satisfy (1) even on the path to $q$.

For a regular source $x$, consider any odd factor $D\mid\sigma(m_x)$ with $\gcd(D,\sigma(m_x)/D)=1$. It contains each of its prime powers in full relative to this row. If $D$ does not contain a child component whose subtree contains $q$, or if $a_q=1$, we have

$$
D\equiv1+2^s\left(\sum_{h\in H_s} v_h(D)\bmod2\right)\pmod{2^{s+1}}. \tag{2}
$$

In fact (1) erases every regular child from this modulus, while $(1+2^s)^j\equiv1+j2^s\bmod2^{s+1}$. This retains the full integer ledger before projecting. Only the parity on the right is needed for this particular query. Among pairwise coprime blocks from one row at most one can hit the path to $q$. Among rows **based at roots** there is only one such path in total. There is none to exclude if $q\in H$ or $a_q=1$.

## 3. Normalized layers force distinct shared targets

Let $x\in H_s$ be regular, $n=a_x+1$, and take an odd prime $P\equiv3\bmod4$ with $P\mid x-1$ and $P^k\parallel n$, $k\ge1$. Write $G_m(z)=1+z+\cdots+z^{m-1}$. For $1\le j\le k$ put

$$
z_j=x^{P^{j-1}},\qquad D_j=G_P(z_j)/P.
$$

These are integers prime to $P$ by the odd-prime lifting identity (or expansion about 1). Every prime $\ell\mid D_j$ has $\operatorname{ord}_\ell(x)=P^j$, since the alternative $z_j\equiv1\bmod\ell$ would give $\ell=P$. Thus the $D_j$ are pairwise coprime. Also $v_2(z_j-1)=s$ since the exponent is odd. Now

$$
P(D_j-1)=(z_j-1)\sum_{i=1}^{P-1}G_i(z_j).
$$

The sum has parity $P(P-1)/2$ modulo 2, which is odd. Consequently

$$
\boxed{v_2(D_j-1)=s.} \tag{3}
$$

**The full-component check.** If $n=P^k d$, then
$\sigma(m_x)=P^k(\prod_j D_j)G_d(x^{P^k})$. At every prime $\ell\mid D_j$ the last factor is $d\bmod\ell$. Therefore the guard in (2) holds precisely when $\gcd(D_j,d)=1$. It holds automatically if $P$ is the largest prime dividing $n$, since $\ell\equiv1\bmod P^j$ gives $\ell>P$. It also holds when $d=1$.

By (2) and (3), each guarded layer outside the possible exceptional path must use at least one $h\in H_s$ to odd exponent. Such $h$ cannot equal $x$. Distinct layers of that source require distinct targets. Thus for $P$ largest,

$$
k\le |H_s|-1+\eta_x,
$$

where $\eta_x=1$ only if a layer meets the exceptional path and $a_q>1$, and is zero otherwise. For $H=\{r\}$ this gives $k\le1$ even without knowing the Euler exponent. This proves the main consequence.

**Joint bound.** For any collection of regular roots $x\in H_s$ as above, take any subcollection $J$ of their guarded, nonexceptional layers. Let $b_h(J)$ count the distinct sources in $J$ whose selected layers are divisible by $h$. Then

$$
|J|\le \sum_{h\in H_s}\min(a_h,b_h(J)).
$$

Assign one odd contribution per layer. The two bounds on the number assigned to $h$ are the exact capacity and the one-use-per-source restriction. This avoids multiplying shared primes but leaves the number and capacities of shared targets uncontrolled. It is a necessary condition, not a complete matching criterion for all row data.

## 4. Sharpness of the information test

At $x=313$, $P=3$, $s=3$, we have $D_1=181^2\equiv9\bmod16$. It is an actual normalized square. Yet any regular child in a regular subtree for this singleton root must be 1 modulo 16. In fact $\sigma(181^2)-1$ has valuation one at 2, too small for a row built from powers of 313 and such children. This example tests the regular-subtree rule. The general argument uses at least two layers to handle the possible Euler path.

On odd squares congruent to 1 modulo 8 the test “1 modulo 16?” needs exactly one extra bit when only the square flag and residue modulo 8 are stored. The squares $17^2$ and $181^2$ have identical stored data but different answers. This lower bound is for the stated input space, not a claim that both extend to valid forests. For inputs already 1 modulo $2^s$, the bit $(D-1)/2^s\bmod2$ composes by XOR. It does not certify the guard. For example $x=7$, $n=57$, $P=3$ gives $D_1=19$ while $19^2\parallel G_{57}(7)$. Dropping the guard would falsely treat a partial component as complete.

## 5. A separate strengthening for a singleton regular root

Use [SR6](Single-regular-root-forces-Euler-exponent-one-2026-12-22-SR6.md) for $a_q=1$ and $q\in C(r)$, and the classical odd-length square classification quoted in SF5. This part depends on those inputs. For every regular $w\ne r$,

$$
\sigma(m_w)=r^{c_w}\prod_{u\in C(w)}m_u,\qquad c_w=e_{wr}.
$$

Every child here is regular. Thus $c_w$ is odd unless $m_w=3^4$ by the classification. In the exceptional case $\sigma(3^4)=11^2$ forces $r=11$, since otherwise the child $11^2$ produces $7\cdot19$ with two distinct odd valuations and neither can be $q$. Hence even the exceptional row pays $r$. It follows that the order of $w$ modulo $r$ divides the odd number $a_w+1$.

The root identity $\sigma(m_r)=q\prod_{u\in C(r),u\ne q}m_u\equiv1\bmod r$ puts $q$ in the same odd-order subgroup of $\mathbb F_r^\times$. Therefore $q\not\equiv-1\bmod r$, **for either residue class of $r$ modulo 4**. The Euler row has no residual $r$ and $(q+1)/2$ is a product of full regular child components, hence a square. Equation (1) gives $q\equiv1\bmod 2^{s+2}$.

Finally if the [CK7](Composite-square-kernel-exponent-collapse-2026-12-22-CK7.md) composite case survives, $n=P^{2e}$ with $P\equiv1\bmod4$. Its forced child $P^{2e}$ is nonexceptional, hence $c_P$ is odd. By (2) applied to that row, $v_2(\sigma(P^{2e})-1)=s$. But $\sigma(P^{2e})-1=P G_{2e}(P)$ and $v_2(G_{2e}(P))=v_2(2e)$ since $P\equiv1\bmod4$ (factor out each doubling). Thus **$v_2(2e)=s$**. This narrows the remaining composite case and does not eliminate it.

## 6. Reproduction and gaps

Run `python3 -B verify_DC18_20261222.py` with Python 3.10+ and assertions enabled. The standard-library checker tests the exact row identities, mixed residual products, normalized layer residues, finite coprimality cases and the examples. These checks do not prove the general lemmas. The argument uses a bottom-up traversal and a one-bit product accumulator for (2) after exact component assignments are known. It makes no factoring-cost assumption and supplies no polynomial-time algorithm for finding the forest.

Open cases include a prime root length, the remaining composite lengths, and multiple shared primes. The challenge in extending (2) is to control the shared-target terms for many sources at once. Separate tests can reuse the same target capacity illegally. No claim about unrestricted odd perfect numbers follows from the one-bit obstruction alone.
