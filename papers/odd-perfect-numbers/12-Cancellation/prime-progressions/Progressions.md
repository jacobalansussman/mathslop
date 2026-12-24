# From one assigned length to many common differences

[Model](README.md) · [Selecting the payments](Spectra.md) · [Finite checks](check.py)

## 1. Statement and status

For a finite set $A$ of integers define

$$
\mathcal D_k(A)=\{d>0:\ \exists a,\ a,a+d,\ldots,a+(k-1)d\in A\}.
$$

The distinct-differences form of **arithmetic Kakeya** says that for every $\epsilon>0$ there is a fixed $k$ for which $|A|\ge |\mathcal D_k(A)|^{1-\epsilon}$ whenever $|\mathcal D_k(A)|$ is sufficiently large. See Green and Ruzsa, [§2, Conjecture 1′](https://link.springer.com/article/10.1007/s10998-018-0270-z). This is an additive conjecture. No assertion about the geometric Kakeya problem is used.

**Theorem 4.** Under the hypotheses of the [overview](README.md), there exists $\epsilon>0$, independent of $k$, such that for **every fixed** $k\ge3$ there are arbitrarily large finite sets $A$ of odd primes and $D\to\infty$ distinct positive differences of $k$-term progressions in $A$ satisfying

$$
|A|\le D^{1-\epsilon}. \tag{1}
$$

All primes in one such $A$ have the same assigned length $m$ and lie in a common cyclic interval of residues modulo $m$ of length $O(P^2L/m)$. The counted differences have form $tq$, with $q$ prime of size comparable to $P^8$, $q\equiv1\bmod m$, and $1\le t\ll P^2L/m$. Each progression lies in one root class of exact order $m$ modulo its $q$.

Thus arithmetic Kakeya implies that this family of odd perfect numbers cannot exist. The theorem is an unconditional reduction, not an unconditional exclusion. The proof does not estimate the old exceptional sets one prime at a time.

## 2. Root classes with many actual primes

Use [Lemma 1](Spectra.md) and denote the selected first-tier targets by $\mathcal Q$. For each $q\in\mathcal Q$ fix its selected $m=m(q)$. Let

$$
K_m=\lceil C P^2 L/m\rceil
$$

with $C$ large enough that every selected input $p$ equals $h+iq$ for $1\le h<q$, $0\le i<K_m$, $h\in H_m(q)$. Write $K=K_m$ when the label is fixed. Uniformly $P^{0.1}\ll K\ll P^{0.9}L$, $\log K\asymp L$, and $K/m\ll P^{-0.2}L$.

For each root $h$ let $I_{q,h}$ be the indices of selected inputs. The sum of their sizes is $\gg P^2\gg mK/L$. Each size is $O(K/L)$ by Brun–Titchmarsh, or the elementary sieve on the progression index. For the latter, a prime $d$ below $K^{1/10}$ forbids one residue since $q>K$. Apply the square weights of [the previous note, §2](../two-obstructions/Sieve.md) with cutoff $K^{1/10}$, counting each joint divisibility condition with error at most one. The resulting error $O(K^{0.4})$ is admissible.

Consequently $\gg m$ roots satisfy

$$
|I_{q,h}|\ge c K/\log K \tag{2}
$$

for a fixed $c>0$. This uses the upper bound per root. A mere average would allow concentration in too few classes.

Every $p$ in these lists has **one** assigned length $m$. Retaining this condition when summing over many targets will be essential.

## 3. A uniform progression lemma for prime values

**Lemma 5.** Fix $k\ge3$ and $c>0$. Let $q>K$ be prime, $1\le h<q$, and $I\subset[0,K)\cap\mathbb Z$ satisfy (2). If $h+iq$ is prime for every $i\in I$, then $I$ contains $k$-term progressions with at least $K^{1-o(1)}$ distinct positive differences. The error is uniform in $q,h,I$ for fixed $k,c$.

The growing step $q$ matters. The usual positive-relative-density statement for subsets of all primes, applied to the whole interval of prime values, would give no such conclusion. Below we verify the needed uniformity in the linear forms condition.

**Proof.** Use Conlon–Fox–Zhao (CFZ), [The Green–Tao theorem, an exposition](https://arxiv.org/pdf/1403.2957), Definition 4.2, Theorem 4.3, and §§8–9. Let $w\to\infty$ sufficiently slowly and $W_0=\prod_{\ell\le w,\ \ell\ {\rm prime}}\ell=K^{o(1)}$. Discard $i=0$. Only $\varphi(W_0)$ classes modulo $W_0$ can occur since $q$ is a unit there and $h+iq>w$. Choose a class $i=b+W_0 n$ with at least $cK/(2\varphi(W_0)\log K)$ selected indices. Write $C_0=h+qb$, coprime to $W_0$. Embed the selected $n$ in the cyclic group of prime order $M$ between $8K/W_0$ and $16K/W_0$, using representatives from $0$ to $M-1$. The support lies in $[0,M/4)$.

Let $s_0=k2^{k-1}$, $Z=M^{1/(100s_0)}$, and take the CFZ smooth cutoff $\chi$ supported on $[-1,1]$ with $\chi(0)=1$, and $c_\chi=\int_0^\infty|\chi'(t)|^2dt$. Put

$$
\Lambda_{\chi,Z}(a)=(\log Z)\sum_{d\mid a}\mu(d)\chi(\log d/\log Z),\qquad
\nu(n)=\frac{\varphi(W_0)}{W_0}\frac{\Lambda_{\chi,Z}(W_0 q n+C_0)^2}{c_\chi\log Z}.
$$

On the selected points $\nu(n)$ equals $H=(\varphi(W_0)/W_0)(\log Z)/c_\chi$ since the values are primes above $Z$. Thus $f=H$ on the selected points and zero elsewhere has $0\le f\le\nu$, average bounded below by a positive constant depending only on $c,k,\chi$, and $H=O_k(\log K)$ for fixed $\chi$.

**Verification of the majorant.** We include the details that let $q$ grow. For any subcollection of $s\le s_0$ forms $\psi_j$ from CFZ Definition 4.2, no two coefficient vectors are proportional. Split the representative cube $[0,M)^{2k}$ into a bounded number of polytopes where the reduced forms equal $\psi_j(x)-a_jM$ with fixed integers $a_j$. Each divisor-sum argument is then

$$
\theta_j=W_0 q\psi_j(x)+C_0-W_0 q a_j M.
$$

Expand the squares as in CFZ (28). Each tuple of divisors $d_j,d'_j\le Z$ has common period $D=\operatorname{lcm}(d_j,d'_j:j\le s)\le Z^{2s}$. On each polytope replace the joint divisibility count by its complete-residue density times the volume. The error divided by $M^{2k}$ is $O_k(D/M)$ by tiling with cubes of side $D$ and bounding the boundary layer. Summing the $O(Z^{2s})$ tuples, including logarithmic factors, gives $O_k(Z^{4s}(\log Z)^{2s}/M)=o(1)$. This error is independent of $q$ and the translations.

For clarity, compare the complete-residue main term to that for $W_0\psi_j+1$ in CFZ Proposition 8.3. At a prime $\ell\le w$ no form can vanish. For $w<\ell\le Z$, the scalar $W_0 q$ is invertible, one form vanishes with probability $1/\ell$, and any two vanish with probability $1/\ell^2$. The last assertion follows from a nonzero fixed two-row minor for each pair, since $w$ eventually exceeds its absolute value. Any additional simultaneous zeros have probability at most $1/\ell^2$. These statements hold for every translation. Primes above $Z$ never divide a divisor index and the two calculations may use identical reference factors there.

Here is why errors of order $1/\ell^2$ suffice even with signed divisor weights. Use the Fourier expansion of $e^t\chi(t)$ as in CFZ §9. For complex exponents $z_j,z'_j$ of real part $1/\log Z$ the local factor is

$$
\mathbb E_{x\bmod\ell}\prod_{j=1}^s
(1-\ell^{-z_j}{\bf1}_{\ell\mid\theta_j})
(1-\ell^{-z'_j}{\bf1}_{\ell\mid\theta_j}).
$$

Products and integrals may first be interchanged at fixed $Z$ by absolute convergence, since the real parts are positive. Equivalently, use the finite product through $Z$ and the full Fourier integrals. Inserting the same reference factors beyond $Z$ does not change either integral because the original cutoff vanishes if a divisor exceeds $Z$. For $\ell>w$ the reference factor is $1+O_k(1/\ell)$ and the difference from it is $O_k(1/\ell^2)$, uniformly in the frequencies. The total product therefore has ratio $1+O_k(1/w)$ to the reference product.

To justify integration of this ratio, on $|\xi_j|,|\xi'_j|\le\sqrt{\log Z}$ write $z=(1+i\xi)/\log Z$ with either Fourier sign convention. As in CFZ §9 the reference product, after multiplication by $((\varphi(W_0)/W_0)\log Z)^s$, is bounded by a fixed polynomial in the absolute frequencies. Indeed for each form the first-order factors match $\zeta(1+z+z')/(\zeta(1+z)\zeta(1+z'))$ with the primes through $w$ removed. Near the pole the full quotient is $O((1+|\xi|)(1+|\xi'|)/\log Z)$, and deleting these primes costs $O(W_0/\varphi(W_0))$ for slowly growing $w$. The other factors have summable errors. Outside this box even the absolute Euler products grow only as a fixed power of $\log Z$ by comparison with $\zeta(1+1/\log Z)^{O_k(1)}$, and the Fourier transforms decay faster than every inverse power. Hence the normalized integral differs from the reference by $o(1)$. The reference value is $1+o(1)$ by CFZ Proposition 8.3, including the factor $c_\chi^{-s}$. Summing the polytope volumes proves the linear forms condition. In particular this use of CFZ does not require its fixed-coefficient statement to hold automatically for a growing prime coefficient.

Apply CFZ Theorem 4.3. The weighted progression count is $\gg M^2$. The $d=0$ contribution is $O(MH^k)=o(M^2)$. Each fixed difference contributes at most $MH^k$, giving $\gg M/H^k=K^{1-o(1)}$ nonzero differences. All terms are in $[0,M/4)$, so the ordinary consecutive differences agree, since they are congruent modulo $M$ and lie in $(-M/4,M/4)$. Reversing a descending progression costs at most a factor two. Returning to $i=b+W_0n$ multiplies differences by $W_0$ injectively. $\square$

## 4. Short intervals modulo the shared length

For a fixed $(q,m)$ and any cyclic interval $I$ of $K$ residues modulo $m$, we claim

$$
\#\{1\le h<q:h\in H_m(q),\ h\bmod m\in I\}
\ll K+B(q,m)\log q. \tag{3}
$$

Write $q=1+mn$. If $h=j+mt$ with $0\le j<m$, the odd order excludes $h=q-1$, so $0\le t\le n-1$. Also $m^{-1}h\equiv t-jn\bmod q$. Consecutive $j$ give adjacent intervals of length $n$ apart from a possible wrap, so the set is covered by at most two cyclic intervals of total length at most $Kn$. Fourier completion on these intervals gives (3), since the nonconstant Fourier absolute sum of each interval is $O(q\log q)$ and multiplication by $m^{-1}$ permutes frequencies.

Choose a fixed $\nu>0$ in the [Bourgain–Glibichuk–Konyagin subgroup estimate](https://people.math.ethz.ch/~kowalski/small-subgroups.pdf) for size at least $q^{1/10}$. Here $m\ge P^{1.1}$, $q\asymp P^8$. Put

$$
\eta=\min(0.19,7\nu)>0.
$$

By (3) at most $O(mP^{-\eta})$ roots belong to any one interval, since $K/m\ll P^{-0.2}L$. If we work with targets outside the previous $E_1$, then $B(q,m)\le P^{0.99}$ and we may instead take any $\eta<0.11$, for instance $0.105$. In either case the saving in the exponent is independent of the requested progression length.

Partition $[0,m)$ into consecutive intervals $I_j$ of length $K$ except possibly the last. At least $\gg P^\eta$ of these intervals contain a root satisfying (2) for each selected $q$. Define $A_{m,j}$ to consist of the selected supplier primes of label $m$ whose residues modulo $m$ lie in $I_j+[0,K-1]$ cyclically. Use the union of suppliers across all the selected targets, counting each base once per set. The enlarged intervals have overlap at most three. Because $q\equiv1\bmod m$, **all** the selected $h+iq$ for $h\bmod m\in I_j$ belong to $A_{m,j}$.

## 5. Counting differences against the cost of the primes

In each occupied interval choose one root satisfying (2). By Lemma 5 it contributes $K_m^{1-o(1)}$ common differences $tq$ inside $A_{m,j}$. They are distinct for different targets in that interval, since $t<K_m<q'$ for every selected target $q'$. Let $D_{m,j}$ count only these recorded differences. Therefore

$$
\sum_{m,j}\frac{D_{m,j}}{K_m}
\gg |\mathcal Q|P^{\eta-o(1)}
\ge P^{8+\eta-o(1)}. \tag{4}
$$

On the other hand, each supplier has only one label and belongs to at most three such sets. From its size bound $pm\le P^{10}L$ we have $1/K_m\le P^8/(Cp)$. Thus

$$
\sum_{m,j}\frac{|A_{m,j}|}{K_m}
\ll P^8\sum_{p\le P^{10},\ p\ {\rm prime}}\frac1p
\ll P^8\log\log P. \tag{5}
$$

In fact (1) of the spectrum note restricts $p$ to $[P^8,P^{10}]$, so the reciprocal sum here is bounded. Counting a prime separately for each target or allowing it to choose a new label at each use would invalidate (5).

Some pair $(m,j)$ consequently has $D=D_{m,j}\ge P^{\eta-o(1)}|A_{m,j}|$. Also

$$
D\le K_m(1+P^8/m)\ll P^{7.8}L,
$$

since $q\equiv1\bmod m$. Thus any fixed $\epsilon<\eta/7.8$ gives (1) for large $P$. In particular $1/80$ works when a positive proportion of the useful targets are outside $E_1$, since $0.105/7.8>1/80$. The sets grow since $D$ grows and $D\le |A|^2$. This proves Theorem 4. $\square$

### 5.1. Many different lengths are necessary

**Corollary 6 (unconditional).** In fact a set of middle labels $\mathcal M$ with $\sum_{m\in\mathcal M}1/m\gg1$ must each furnish (1). They occupy $\gg L$ distinct dyadic intervals. The label selection can be made before fixing $k$.

To see this, let $n_m$ count the targets assigned to $m$ and $U_m$ be the union of their selected suppliers. Brun–Titchmarsh gives $n_m\ll P^8/(mL)$. Here $\sum n_m\gg P^8/L$ and $\sum 1/m\ll 1$ over the whole middle band by the prime reciprocal estimate. Thus those $m$ with $n_m\ge c_1P^8/(mL)$ have reciprocal sum bounded below, for small fixed $c_1$. Also $\sum m|U_m|\ll P^{10}L$ because each prime is charged at just one label, $mp\le P^{10}L$, and the reciprocal sum over the relevant primes is bounded. Labels violating $|U_m|\le C_1P^{10}L/m^2$ therefore have reciprocal sum $O(1/C_1)$. Take $C_1$ large and retain the labels satisfying both tests.

For every retained $m$, the total recorded differences over its intervals are at least $n_m P^\eta K_m^{1-o(1)}\gg (P^{10}/m^2) P^{\eta-o(1)}$. The total size of those sets is at most $3|U_m|$. The same pigeonhole argument now applies at each such label. Each dyadic interval contributes $O(1/L)$ to the reciprocal sum, proving the final assertion about spread. In particular the same prime sets cannot be reused at different labels, even though the intervals within one label may overlap.

## 6. Higher-order compatibility and the scope of amplification

The same argument gives structures beyond an isolated progression.

**Disjoint preceding suppliers.** At a selected $q$, take any two selected primes on the same root line, $p=h+iq$ and $p'=h+i'q$. An incoming regular base common to both would have a prime length $r$ dividing both $p-1$ and $p'-1$. This forces $r\mid (i-i')q$, impossible because $0<|i-i'|<K_m<P/2\le r<q$. Even their sets of incoming regular **lengths** are disjoint. Each progression in the proof thus carries $k$ disjoint groups of $\gg m$ preceding primes. The Euler prime is excluded from this statement. Applied to a whole root class satisfying (2), the argument forces $\gg K_m/L$ distinct incoming lengths and $\gg mK_m/L\gg P^2$ distinct preceding primes on that one line.

**An exact tensor calculation.** For the $n$ selected primes on one line let $v_i$ be the zero-one row on the regular predecessor primes that feed its $i$th member, restricted to the chosen incoming length. The two-step incidence matrix $V$ satisfies $VV^{\mathsf T}=\operatorname{diag}(\|v_i\|_2^2)$, with every diagonal entry $\gg m$. For a subset $I=\{i_1,\ldots,i_s\}$ of distinct indices take

$$
w_I=\sum_{\pi\in S_s}v_{i_{\pi(1)}}\otimes\cdots\otimes v_{i_{\pi(s)}}.
$$

The supports of different summands are disjoint, even across different $I$. Hence the symmetric tensors have rank $\binom ns$ as a collection, and $\|w_I\|_2^2=s!\prod_{i\in I}\|v_i\|_2^2$. Each coordinate records a tuple of distinct preceding primes. The exact computation stops at one line. Different lines may have overlapping supports, so adding these ranks over all lines would be unjustified. The global calculation in (5) instead uses uniqueness of the middle label.

**Finite illustration.** With $m=67$, $q=1609$ and $h=619$, the indices $0,6,12,18$ give the primes $619,10273,19927,29581$ of common difference $6q$. All four have order 67 modulo $q$. The prime divisors above 22 of the four numbers $p-1$ are respectively $103,107,41,29$, one each. This illustrates disjointness in a single root class. No perfect number is being asserted.

**Tensor powers.** For fixed $A=A_{m,j}$ record one start for each of the $D$ differences. For any $s\ge1$ choose an integer base $B>2\max A$ and use all digit vectors in $A^s$ to form integers $\sum_{i=0}^{s-1} a_i B^i$. The resulting set has exactly $|A|^s$ members and at least $D^s$ common differences, by taking the progressions coordinatewise with the same progression index. Permuting coordinates permutes the straight-line witnesses, and choosing the digits independently gives the full product count. This realizes the amplification explicitly. The output integers need not be prime. The exponent ratio $\log|A|/\log D$ stays unchanged, so repetition alone cannot prove the missing inequality.

**Precise open input.** It suffices to rule out (1) for the restricted sets produced here for some fixed $k$ at the stated gap. The full arithmetic Kakeya conjecture would do this. Neither the relative Szemerédi theorem nor the subgroup bound asserts it. This is one sufficient route alongside the [two spectral estimates](Spectra.md).

## Sources

* Ben Green and Imre Z. Ruzsa, [On the arithmetic Kakeya conjecture of Katz and Tao](https://arxiv.org/abs/1712.02108), §§1–2, in particular the version with arbitrary distinct positive differences.
* David Conlon, Jacob Fox and Yufei Zhao, [A relative Szemerédi theorem](https://arxiv.org/abs/1305.5440), Theorem 2.4, and [The Green–Tao theorem, an exposition](https://arxiv.org/abs/1403.2957), Theorem 4.3 and Propositions 8.3–8.4. The growing-step argument in §3 above is included for review.
* Emmanuel Kowalski, [Exponential sums over small subgroups, revisited](https://people.math.ethz.ch/~kowalski/small-subgroups.pdf), for the subgroup estimate of Bourgain, Glibichuk and Konyagin.
