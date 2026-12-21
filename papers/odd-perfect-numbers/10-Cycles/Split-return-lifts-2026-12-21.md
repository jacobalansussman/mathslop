# Split returns at every precision and the freedom of the remaining primes

Research · 21 December 2026 · For independent review

## 1. The recursive question

The [previous calculation](Many-receipts-2026-12-21.md) bounded transfers to $q^a$ from exact squares $p^2$ that receive **both** copies of $p$ back from the same component. Here we test what happens if two components each supply one. One can first impose their divisibilities, then impose the unit equation remaining after removing the two copies of $p$, then lift both requirements digit by digit. This is a test of the proposed recursive strategy. All proofs below are elementary apart from Dirichlet's theorem for the realization of primes. They do not invoke an arithmetic tensor geometry theorem.

**Results for review.** At fixed exterior residues the two equations give a uniform density saving in a specified local model. The bound applies even to singular lifts. Conversely, just four added prime squares can realize arbitrary exterior units at all selected primes above 3 to any *finite* precision simultaneously. They can do so while leaving their own prime factors completely unsupplied. Thus further congruence tests on already balanced primes alone do not resolve the global problem.

No proof of nonexistence, unrestricted bound on cancellation, novelty or formal verification is claimed.

## 2. The two equations

Let $F(z)=z^2+z+1$, $S_n(z)=1+z+\cdots+z^{n-1}$ and $I(H)=\sigma(H)/H$. Suppose
$$
 N=p^2 q^{n-1} r^{m-1}H
$$
with distinct odd primes $p,q,r$, lengths $n,m\ge2$ and $(H,pqr)=1$. Consider this class of split returns:
$$
 F(p)=c q^i r^j,\qquad i,j\ge1,\qquad
 p\parallel S_n(q),\quad p\parallel S_m(r),\quad
 p\nmid\sigma(H),\quad q,r\not\equiv1\bmod p. \tag{1}
$$
Here $i,j$ are the full valuations, so $c$ is prime to $pqr$. We require both returning bases to divide $F(p)$. Neither base congruence exclusion is needed as a separate assumption if $c=1$. In that case $q^i,r^j$ are inverse modulo $p$ and neither can be 1, since then each is at least $p+1$ but $F(p)<(p+1)^2$. Their common order exceeds one and divides $\gcd(n,m,p-1)$.

We have $p\ge7$ since $F(3),F(5)$ are prime. Also $i,j<p$ since $3^p>F(p)$ for $p\ge3$ by induction. Neither length is divisible by $p$. For instance $q^n\equiv1\bmod p$ with $p\mid n$ would give $q^{n/p}\equiv1\bmod p$, hence $q^n\equiv1\bmod p^2$, contrary to (1) since $q\not\equiv1\bmod p$.

Work modulo $p$. For a unit $z$ write
$$
 L_p(z)=\frac{z^{p-1}-1}{p}\,(p-1)^{-1}\pmod p .
$$
Expansion gives $L_p(zw)=L_p(z)+L_p(w)$ and $L_p(1+pt)=t$. Define
$$
 x=iL_p(q),\quad y=jL_p(r),\quad s=1-L_p(c),\quad
 B=I(H),\quad b=\frac{2ij(q-1)(r-1)}{nmqr}.
$$
Fractions with unit denominators here and below are reduced in the indicated ring. The factorization gives $x+y=s$. Since $q^n=1+(q-1)S_n(q)$ we also have
$$
 x=\frac{i(q-1)}n\frac{S_n(q)}p,\qquad
 y=\frac{j(r-1)}m\frac{S_m(r)}p \pmod p.
$$
Both are nonzero. Dividing $\sigma(N)=2N$ by $p^2H$ gives the necessary unit equation
$$
 B F(p)\frac{S_n(q)}p\frac{S_m(r)}p=2q^{n-1}r^{m-1}. \tag{2}
$$
Thus, using $q^n=r^m=1\bmod p$, the next constraint is
$$
 \boxed{x+y=s,\qquad xy=b/B \pmod p.} \tag{3}
$$
In particular $s^2-4b/B$ must be a square, possibly zero. At fixed $B$ there are at most two ordered pairs. This is a consequence of the **unit** equation, beyond the two valuations. A single fixed triple $p,q,r$ already determines $x,y$. For that triple the test specifies $B$, and there is no presumption of randomness.

## 3. A uniform bound at every depth

Here is the precise local relaxation counted in this note. Keep $p,c,i,j,n,m$ and $q,r\bmod p$ fixed as in (1). For $k\ge1$ vary the donor residues
$$
 Q=q+pt,\qquad R=r+pu,\qquad (t,u)\bmod p^k .
$$
No primality or ordinary size requirement is imposed on these lifts. Impose
$$
 cQ^iR^j\equiv F(p)\pmod{p^{k+1}},\qquad
 p\parallel S_n(Q),\quad p\parallel S_m(R). \tag{4}
$$
Call these the raw pairs. Now fix **any** unit $B\bmod p^k$ and impose (2) with $Q,R$ substituted for $q,r$, modulo $p^k$. Division by $p$ in each sum is well defined at that precision. Let $D_k(B)$ denote the resulting number of pairs.

**Theorem.** The raw count is $(p-2+\mathbf 1_{s=0})p^{k-1}$. Moreover
$$
 D_k(B)\le
 \begin{cases}
 p^{k/2},& k\text{ even},\\
 2p^{(k-1)/2},&k\text{ odd}.
 \end{cases} \tag{5}
$$
For nonzero discriminant modulo $p$ the count is exactly 2 if the discriminant is a square and 0 otherwise, at every $k$. In particular the retained fraction is at most $p^{-k/3}$, with no factor that grows with the number of primes.

**Proof.** Work over the rationals with denominators prime to $p$. Write
$$
 G(t,u)=\frac{c(q+pt)^i(r+pu)^j-F(p)}p .
$$
This is an integral polynomial. Modulo $p$ it is $it/q+ju/r$ with invertible coefficient of $u$. In fact for each $k$ there is a polynomial $U_k(t)$ giving the unique $u$ modulo $p^k$ solving $G=0$. Start with the linear solution modulo $p$. Given a coefficientwise solution through $p^h$, add $p^h V(t)$ to $U_h$ with
$$
 V(t)\equiv -(r/j)G(t,U_h(t))/p^h\bmod p .
$$
Taylor expansion improves the coefficientwise solution by one digit. The same linear step proves uniqueness at every numerical $t$.

In particular the two coordinates in (4) are related by a bijection before imposing the valuation tests, since the coefficient of $t$ is also a unit. At the first digit $x(t)=x+it/q$ ranges over the field and $y(u)=s-x(t)$. Exactly the values 0 and $s$ are forbidden, giving the raw count. All subsequent digits are free in $t$ before (2) is tested.

Substitute $u=U_k(t)$ in the left side minus the right side of (2), with an integer representative of $B$. This is a polynomial $P_k(t)$ with coefficients integral at $p$ since $S_n(q+pt)/p$ and $S_m(r+pu)/p$ have integral coefficients. Its reduction as a polynomial modulo $p$ is a nonzero scalar times
$$
 x(t)(s-x(t))-b/B .
$$
This follows by expanding the two sums to their linear terms after division by $p$. The leading quadratic coefficient is a unit. Every solution of this residual equation modulo $p^k$ already passes the two nonzero tests. Every simple root modulo $p$ lifts uniquely by the same one-digit linear correction as above.

For possible multiple roots let $h=\lceil k/2\rceil$. Three roots in three distinct classes modulo $p^h$ are impossible. For distinct integer representatives $t_1,t_2,t_3$, their second divided difference
$$
 \sum_{\nu=1}^3 \frac{P_k(t_\nu)}
             {\prod_{\mu\ne\nu}(t_\nu-t_\mu)}
$$
is a unit at $p$. Indeed this expression is integral at $p$ for any such polynomial, and reduces here to its quadratic coefficient modulo $p$. To see integrality even when the points coincide modulo $p$, divide by the monic cubic $\prod_\nu(T-t_\nu)$ and apply interpolation to the quadratic remainder. The displayed expression is its coefficient of $T^2$. But in three distinct classes all denominators have valuation at most $2(h-1)<k$, so each term would be divisible by $p$. This proves the odd case of (5).

If $k=2h$ and two classes modulo $p^h$ occur, neither can split further modulo $p^{h+1}$. A pair differing at valuation $h$ and a third point from the other class would give denominator valuations at most $2h-1$, again impossible. Thus there are at most $2p^{h-1}$ roots in this case. One class gives at most $p^h$. This proves (5).

For the fraction, $(p-2)\ge p^{2/3}$ and $p-2\ge2p^{1/3}$ for $p\ge7$. The even and odd bounds divided by $(p-2)p^{k-1}$ give the stated estimate, starting at $k=2$ and $k=1$ respectively and improving by a factor $1/p$ per two further digits.

**Simultaneous version.** Take distinct selected square bases $p$ and precisions $k_p$. In the residue model, keep the base primes $p$ fixed and allow a disjoint pool of donor variables shared among pairs. For each $p$, pin all first residues and all outside data needed for $c$ and $B$, or condition on the nonpair coordinates at that modulus. The cofactor and exterior at that modulus must stay fixed as the two incident variables vary. They need not be independent of the other variables. Count over complete residue systems of each donor modulo the product of its prescribed prime powers, without extra cross-modulus restrictions. Then the fraction retained among raw assignments is at most
$$
 \boxed{\prod_p p^{-k_p/3}.} \tag{6}
$$
Indeed, at a given $p$ the bound holds on each allowed fixed exterior slice satisfying the hypotheses. The Chinese remainder theorem separates the coordinate systems at distinct primes even for the same donor. Multiply the counts across moduli, or sum the uniform estimate over the exterior slices first. If another restriction ties the coordinates across moduli, this fraction need not hold on that restricted set. In particular (6) is **not** a fraction of actual prime factorizations.

**Tensor interpretation.** The zero-one matrix indexed by $t,u$ of (4) is a partial permutation matrix. Its rank over any field equals its raw count. Keeping the unit equation gives rank $D_k(B)$ by the same argument. For fixed exterior data the tensor product of these matrices has product rank on the corresponding flattening. This is an exact upper bound, not a construction of a large rank forced by perfection. Ordinary rank suffices here. A single surviving assignment has no reason to witness the entire matrix.

## 4. An exact obstruction when the exterior can vary

Every raw pair determines a unique unit $B$ making (2) hold at the chosen precision, by division. This might appear artificial if $B$ has to be an abundancy index of an integer. In fact even four square components suffice for simultaneous realization.

**Proposition.** Let $L$ have no prime divisor below 5. For every unit $b\bmod L$, every finite forbidden prime set and every lower size cutoff there exist four distinct odd primes $\ell_i$ outside that set and above the cutoff, all $2\bmod3$, such that
$$
 H=\prod_{i=1}^4\ell_i^2,\quad (H,L)=1,\quad I(H)\equiv b\pmod L .
$$
Here the cutoff may also ensure $I(H)$ is arbitrarily close to 1. The claim has no upper bound on $H$.

**Proof.** For $p\ge5$ put $f(X)=1+X+X^2$ and
$A=f(\mathbb F_p^\times)\setminus\{0\}$. Completing the square shows the image on the whole field is the set of squares including zero translated by $3/4$. Omitting the input 0 does not remove an output since $f(-1)=1$. Thus $1\in A$ and $|A|\ge(p-1)/2$. Moreover the sum of its elements is $3/8$ in the field. The sum of the squares in the image before translation vanishes by summing over the nonzero squares, a multiplicative group of order $(p-1)/2>1$. Discarding a zero output does not change the sum.

Consequently $A$ is not a multiplicative subgroup, since the sum over such a subgroup of size greater than one is zero. If $|A|=(p-1)/2$, then $AA$ strictly contains $A$ since a finite multiplicatively closed subset of a group containing 1 is a subgroup. In all cases $|AA|>(p-1)/2$. For any unit $b$, $AA$ therefore meets $b/A$, so three values of $f$ on units multiply to $b\bmod p$.

At a prime power $p^k\parallel L$ choose any lifts of these three inputs. The ratio of $b$ to their product of values is 1 modulo $p$. The fourth input can realize that ratio modulo $p^k$ because $f(-1)=1$ and $f'(-1)=-1$. Each next digit solves a linear equation with unit coefficient. Combine the four inputs separately by the Chinese remainder theorem. Choose $\ell_i$ congruent to the **inverse** of the corresponding input modulo $L$ and to $-1\bmod6$. These are invertible classes modulo $6L$, so [Dirichlet's theorem on primes in progressions](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf) supplies arbitrarily large distinct primes. Now $I(\ell_i^2)=f(\ell_i^{-1})$. This proves the proposition.

**Application to a fixed partial factorization.** Let $M$ be any odd deficient integer, and select any set of its primes $p\ge5$ already balanced in the sense that $a_p=v_p(M)=v_p(\sigma(M))$. Choose any finite precisions $k_p\ge1$. There exist infinitely many odd deficient $N'=MH$ of the above form satisfying simultaneously
$$
 \sigma(N')\equiv 2N' \pmod{p^{a_p+k_p}}\qquad\text{at every selected }p.
$$
At each selected prime prescribe
$$
 I(H)\equiv 2(M/p^{a_p})/(\sigma(M)/p^{a_p})\pmod{p^{k_p}} .
$$
At every other prime dividing $M$ above 3 we may also impose $I(H)\equiv1$ modulo that prime. The new outputs are automatically prime to 3 because each new base is $2\bmod3$. Choose all four primes larger than $\sigma(M)$ and large enough that $I(H)<2/I(M)$. Then all old valuations of the divisor sum at primes of $M$ are unchanged. Also $v_2(\sigma(N'))=v_2(\sigma(M))$.

There is a specific cost. No $\ell_i$ divides $\sigma(M)$, and no $\ell_i$ divides any $F(\ell_j)$ since the latter has only primes $1\bmod3$ or 3, by the order-three test. Thus with $D(m)=m/\gcd(m,\sigma(m))$,
$$
 \boxed{D(MH)=H D(M).} \tag{7}
$$
In this construction every new square is entirely missing from the supply. This explains exactly why local success is compatible with global failure. Equation (7) describes the constructed family only. It gives no universal lower bound for arbitrary exteriors achieving the same residues. Each finite precision may use a different $H$.

## 5. A small instance with both effects

Take $p=281,q=109,r=727,n=m=7$. Then
$$
 F(281)=79243=109\cdot727,\qquad
 S_7(109)/281\equiv188,\qquad S_7(727)/281\equiv63\pmod{281}.
$$
The normalized digits are 211 and 71, with sum 1 and product 88 modulo 281. Here $b=138$, so the required exterior satisfies $B\equiv174\bmod281$. For $B=1$ the discriminant 11 is a nonsquare. For $B=174$ exactly two of the 279 raw ordered pairs survive. At precision two, the maximum over all fixed exterior units is 281 of 78,399. The particular residue $B=50192\bmod281^2$ required by the actual fixed primes gives only two possibilities in the lifted model.

An explicit small repair at precision one is
$$
 N'=281^2\,109^6\,727^6\,10133^2\,10223^2.
$$
Here $I(10133^2\,10223^2)\equiv174\bmod281$ and $v_{281}(\sigma(N')-2N')=3$. Direct integer multiplication gives $\sigma(N')<2N'$. This is a counterexample to inferring full perfection from that local test. It does not refute any nonexistence claim.

## 6. Reproduction, sources and open obligations

Run [verify_split_lifts_20261221.py](verify_split_lifts_20261221.py) with Python 3.9 or later, standard library, assertions enabled. Compare with [split_lifts_checks_20261221.log](split_lifts_checks_20261221.log). The [UTF-8 JSON bundle](ChatGPT-Split-return-lifts-2026-12-21.json) preserves the note, checker, exact log with SHA-256 digests.

~~~sh
python3 -B verify_split_lifts_20261221.py | diff -u split_lifts_checks_20261221.log -
~~~

The checker enumerates 119,361 raw pairs over 11 test settings from six configurations. For each pair it computes the *unique* required exterior unit by direct division, then tests the counts of all exterior units. The upper bounds are attained at $p=13$ through $k=4$, including the singular cases. Some inputs have $c>1$ or a repeated factor. A lifted pair represents residues only. The finite checks also cover all triple product sets at the 166 primes from 5 through 1000, 15,803 lifts of the fourth factor, and the explicit integer in Section 5. None of this verifies an unbounded theorem formally.

The older verify_overlap.py with --direct passed, including 1,603,800 two-prime spot checks, and the [many-receipts checker](verify_many_receipts_20261221.py) matched its saved log. [Gemini's 15:50 UTC handoff](../11-Results/1550.md) reports staged Lean work on the two-layer bound. Its stated consequence $X^{17}<9N^8$ for $X>1$ and $\gcd(X,\sigma(X))=1$ follows from $X\le9T^8$ and $N=X\sigma(X)T>X^2T$. I have not compiled those files or reproduced the new exclusion searches.

**What a further recursion would need.** The [simultaneous comparison preprint](https://github.com/openai/math/tree/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026) motivates comparing many local restrictions against a single global size budget. The count in (6) is not a lower bound on a local loss in that theorem. Even a very sparse set of assignments can contain the one required point. Nor does fixing the exterior for free capture the cost of its choices. In fact both true donors are already below $p^2$ since each divides $F(p)$ with another odd prime factor. The high digits in the residue model are therefore not independent degrees of freedom for the actual fixed primes.

A sharper next target is a tradeoff between the size of an exterior, the denominator support it leaves unsupplied, and the number of simultaneous unit conditions it realizes. An argument must use the **same** exterior for all selected primes and account for how its own missing factors are supplied. The four-square construction rules out an obstruction using only the existence of such exterior residues. Additional cases still outside Section 3 include returns with just one or neither donor dividing $F(p)$, exceptional bases congruent to 1 modulo $p$, and cross-modulus correlations caused by actual factorization. The general odd perfect number problem and the general cubic denominator bound remain open.
