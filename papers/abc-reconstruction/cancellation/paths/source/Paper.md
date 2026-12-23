# How much must split?
## Prime-power paths in a hypothetical odd perfect number

Suppose N is odd and σ(N) = 2N. For each exact prime power pᵃ in N, its **row** is the divisor sum 1 + p + … + pᵃ. Exactly one exponent is odd. Call its prime q the Euler prime and call the remaining rows regular.

In a regular row an **active prime** is a prime divisor r of the row for which p has multiplicative order greater than two modulo r. Call the row **split** if at least two distinct primes are active. Define S as the product of the full prime powers belonging to split regular rows. The Euler component is always excluded from S.

> **Main result proposed for review.** For every ε > 0 there is a constant K depending only on ε such that every odd perfect number satisfies

$$ N^{4/19-\varepsilon}\le K_{\varepsilon}\, S,\qquad S=\prod_{\substack{p\ne q\\p\ \mathrm{split}}}p^{a_p}. $$

Equivalently, on any sequence of odd perfect numbers tending to infinity, split regular components must account for at least 4/19 of the logarithm in the limit inferior. This does not assert that such a sequence exists. Few very large components could meet the bound.

### Three steps in the argument

**Separate the rows.** Previously we followed rows indexed by selected Fermat primes. Here we consider every regular row with a single active prime. Outside a finite exceptional set these rows form disjoint paths. A special quadratic equation can occur only at the start.

**Measure who supplies whom.** Contract each path to its terminal prime power, retaining the identity of the supplying row. We show that the Euler row can send only a negligible share of the total logarithm back into its own path. This gives the preliminary exponent 1/5.

**Test the last two predecessors.** A putative counterexample to 4/19 would force a large split row to supply a particular prime and receive a payment back through the Euler row. Two polynomial computations rule out the necessary coincidences.

This AI-assisted mathematical draft uses the public many-term abc theorem and Siegel’s theorem. Its deductions are unformalized. The existence, finiteness and nonexistence questions for odd perfect numbers remain open here.

---
# From divisor sums to paths
## 01   /   Structure of the regular rows

Write G_n(x) = 1 + x + … + xⁿ⁻¹. Each odd prime in any row belongs to the support of N. The total exponent supplied to a prime r is a_r, since σ(N) = 2N. Exactly one row is even and divisible by two just once. Its base q and exponent a_q are both 1 modulo 4 by pairing successive terms. The other lengths n = a_x + 1 are odd.

### Why a single active prime forces a prime length

For each divisor d > 1 of odd n, the d-th cyclotomic factor at x has a prime of order d. Indeed, it is odd. For an odd prime p with order m dividing d, lifting gives valuation in xᵐʲ − 1 equal to the valuation in xᵐ − 1 plus the valuation of j. Removing earlier cyclotomic factors, a contribution at d > m is possible only at d = mpᵏ with k ≥ 1, and then only once. Such a p is the largest prime factor of d since m divides p − 1. The complex root product for the factor exceeds 2 raised to φ(d), hence exceeds p since φ(d) ≥ p − 1. This proves the assertion.

Different divisors need different active primes. Therefore a nonsplit regular row has an odd prime length f. The only possible inactive factor is f itself, with valuation one by lifting. Write its active edge as x → r. Then

$$ G_f(x)=c r^e,\quad c\in\{1,f\},\quad c=f\ \Longleftrightarrow\ f\mid x-1,\quad f\mid r-1. $$

In particular c ≤ x and, when c > 1, x ≥ 2f + 1. For example, G₃(13) = 3 · 61 gives a single active edge, while G₃(11) = 7 · 19 gives a split row.

> **Path lemma.** One absolute finite list of rows can be removed so that active outputs of the remaining nonsplit rows are distinct. Every remaining edge has e = 1, except possibly an initial edge x → z with x² + x + 1 = 3z². No retained edge enters the source of such an edge.

Pages 3–5 prove the lemma. Every exponent-one edge strictly increases the base since G_f(x)/c > x. Thus the remaining edges form disjoint paths ending at q, at split rows or at removed rows. A terminal with no predecessor forms a path by itself. We call a retained edge ordinary when its output exponent is one. The product of all removed input powers is bounded independently of N.

---
# Eliminate a shared output
## 02   /   The large lengths in the path lemma

We use [1] in the following form. For three nonzero integers summing to zero, divide their maximum absolute value by their common gcd. The result is at most a constant times the radical of their original product to the power 1 + ε. The radical multiplies distinct prime factors. All constants here are independent of the row lengths.

### Repeated outputs within a row

From xᶠ = 1 + c(x − 1)rᵉ and e ≥ 2 we have r² < 2xᶠ⁻¹/c. With ε = 1/10 this gives

$$ \operatorname{rad}(x(x^f-1))\le xc(x-1)r<\sqrt{2f}\,x^{(f+3)/2},\qquad x^{(9f-33)/20}\ll (2f)^{11/20}. $$

For f ≥ 5 this first bounds f, then x. For f = 3 and e ≥ 3 we have r³ < 2x² and the radical is at most a constant times x to the power 8/3. Since 44/15 < 3, x is bounded. When f = 3 and e = 2, the case c = 1 lies strictly between consecutive squares. This leaves the stated Pell case.

### Two distinct sources with the same exponent-one output

Take G_f(x) = cr and G_g(y) = dr with f ≤ g. Put A = c(x − 1), B = d(y − 1). Eliminating r gives

$$ Bx^f-Ay^g+(A-B)=0. $$

Here A ≠ B by uniqueness of prime factorization, and the gcd is at most |A − B|. The normalized maximum exceeds r. With L = log r, the lengths are O(L) since r > xᶠ⁻² and similarly for y. We also have xᶠ⁻¹ < cr and yᵍ⁻¹ < dr.

If g ≥ 11 and f ≥ 5, bound the radical by xyAB|A − B|. Its logarithm is at most

$$ \left(\frac{3}{f-1}+\frac{2}{g-1}\right)L+O(\log L)\le \frac{19}{20}L+O(\log L). $$

If g ≥ 11 and f = 3, use B(2x + 1)² + 3B + 4c = 4cyᵍ. The gcd is at most 3B + 4c and the normalized maximum is at least a fixed positive multiple of r. The radical divides the product of the distinct primes in 4cB(2x + 1)(3B + 4c)y. Its log is at most (1/2 + 3/10)L + O(log L). Taking ε = 1/25 suffices in both cases. Bounded r bounds both rows.

---
# Six polynomials and one conic
## 03   /   Small lengths in the path lemma

For f in {3,5,7} and c in {1,f}, put P = G_f/c. If both rows use the same polynomial, monotonicity precludes a collision. Otherwise consider P(x) = Q(y) for two different members of this list.

### A differential on every component

The six polynomials have pairwise disjoint sets of finite critical values. One exact certificate computes the following six polynomials in T. All fifteen pairwise resultants are nonzero modulo 11. The script and the table on page 12 supply the details.

$$ R_{f,c}(T)=\operatorname{Res}_X\left(G_f'(X),G_f(X)-cT\right). $$

It follows that the affine curve is smooth. On the smooth projective model of each geometric component, both x and y are nonconstant. The differential dx/Q′(y) = dy/P′(x) has no affine pole because at least one denominator is nonzero at each point. At infinity x and y have simultaneous poles of orders a and b, with ma = nb for m = deg P, n = deg Q. In characteristic zero the order of the differential there is

$$ (n-1)b-a-1=\frac{mn-m-n}{\gcd(m,n)}j-1,\qquad j\in\mathbb Z_{\ge1}. $$

This is nonnegative for all degree pairs here except (2,2). The nonzero regular differential forces genus at least one. There is a point at infinity, so Siegel’s theorem [2] gives finitely many integral solutions. Apply it component by component over a number field of definition. This argument needs no irreducibility assumption on the whole equation.

### Two quadratic rows

In the remaining case G₃(y) = 3G₃(x), write a = 2x + 1 and 3b = 2y + 1. Then a² − 3b² = −2. Every positive solution has a + b√3 = (1 + √3)(2 + √3)ⁿ. Indeed for b > 1 multiplication by 2 − √3 gives positive coordinates and decreases b, ending at (1,1).

The pair (a,b) modulo four cycles through (1,1), (1,3), (3,3), (3,1). Odd x and y force n = 2k + 1 with k ≥ 1. Write A_j + B_j√3 = (2 + √3)ʲ. Then

$$ x=(A_k+3B_k)A_{k+1}. $$

This follows by multiplying the powers at k and k + 1 and using Aₖ² − 3Bₖ² = 1. Both factors exceed one, contradicting primality.

---
# Where a Pell row can occur
## 04   /   Completing the path lemma

Write x² + x + 1 = 3z². Two such rows with a common z have the same x. Two consecutive Pell edges x → z → w are impossible. In fact

$$ 6w-(2x+1)=\sqrt3+\frac9{6w+\sqrt3(2z+1)}+\frac3{2\sqrt3 z+2x+1}. $$

This follows by subtracting squares twice. Since z ≥ 7, the right side lies strictly between 1 and 3 while the left side is an odd integer.

### Attach the other row

It remains to handle G_f(u) = ct with t equal to x or z. The first case is an edge entering a Pell source, the second a merger. All odd prime lengths are allowed. Set B = c(u − 1). Since x ≡ 1 modulo 3, the following number is an algebraic integer of norm one.

$$ \eta=2z+\frac{2x+1}{3}\sqrt3,\qquad 4x=\sqrt3(\eta-\eta^{-1})-2,\qquad 4z=\eta+\eta^{-1}. $$

Substitution in uᶠ = 1 + Bt gives respectively

$$ \begin{aligned}4u^f+(2B-4)-\sqrt3 B\eta+\sqrt3 B\eta^{-1}&=0,\\4u^f-4-B\eta-B\eta^{-1}&=0.\end{aligned} $$

Drop the zero term if B = 2 in the first line. In the positive embedding exactly one sign differs, so no proper nonempty subsum vanishes. By [1] the absolute logarithmic projective height is at most 3.1 times the finite radical count plus a constant, also for the shorter sum. The ratio of the final terms is ±η², giving height at least log η > log t. Since η is a unit, all contributing primes lie above divisors of 6uB max(1,B − 2). The sum of log norms divided by the field degree above any prime is at most its logarithm. Therefore

$$ (f-1)\log u-\log f<3.1\left(\log6+3\log u+2\log f\right)+O(1). $$

This bounds f and u for f ≥ 11. For f = 3, 5, 7 put P = G_f. The equations are P² + cP + c² = 3c²z² or 12P² − 3c² = c²(2x + 1)². All twelve left sides have degree at least four and are squarefree modulo 11. Apply [3]. Removing the repeated exceptions of page 3 and all rows in the finite bad pairs just proved establishes the path lemma.

---
# What survives contraction
## 05   /   Keeping the source of each payment

Let I be the terminal set, including the removed rows as terminals. Write T_i = i raised to its exact exponent and V_i for all bases on the path ending at i, including i. The discarded rows still contribute their full divisor sums to the accounting. For each pair of terminals define

$$ M_{ij}=\sum_{r\in V_j}v_r(\sigma(T_i))\log r,\qquad H_i=\log T_i,\qquad X=\log N. $$

These are nonnegative real weights. In particular the row index records who supplied the factors. We always discuss limits along hypothetical sequences with X tending to infinity. A bound o(X) divided by X tends to zero on every such sequence.

### The two margins of the matrix

Let A_j be the product of the nonterminal input powers on path j. For each retained row separate the small factor c from its active power. Write L_j for the product of those c on path j and L for their total product. Then L ≤ τ(N), since c divides its own row length, so log L = o(X). For completeness, for any fixed ε > 0, a + 1 ≤ p raised to εa for all sufficiently large primes p and all a ≥ 1. For the finitely many smaller p the ratio has bounded maximum.

Let J_j be the total log weight of all the small factors c that land in V_j, regardless of source. All active edges stay within their path. Taking logs of the exact valuation balances gives

$$ \sum_j M_{ij}=H_i+\log\frac{\sigma(T_i)}{T_i}-\mathbf1_{i=q}\log 2,\qquad \sum_i M_{ij}=H_j-\log\frac{\sigma(A_j)}{A_j}+\log L_j-J_j. $$

For the second equality the nonterminal active powers in the path multiply to σ(A_j)/L_j. Every odd prime in a row divides N. All small factors together have weight log L. The product of all abundancy ratios is 2. Thus both margins equal the vector H up to total absolute error at most 3 log 2 + 2 log L.

> **The issue left by both margins.** They allow the entire matrix to lie on its diagonal. In the actual arithmetic, the contribution from a terminal back into its own path is small. The next page proves this directly for every possible terminal exponent.

For the main bound it suffices to know this for q. Keeping the whole matrix also identifies what a learner can infer from measurements on cuts.

---
# A terminal can return very little
## 06   /   The diagonal estimate

We prove Mᵢᵢ = o(H_i) uniformly as the terminal power grows. Fix terminal p with exponent a and write H = a log p. Its own base contributes nothing. A preceding ordinary edge x → y has input exponent b, length b + 1, and y = G_{b+1}(x)/c. Only an initial Pell edge may be different.

### Track a finite suffix as a rational polynomial

Compose all ordinary maps after y, then apply G_{a+1} to the terminal. The result is F(y) = σ(pᵃ), where F = P/D with P an integer polynomial with nonnegative coefficients, D a positive integer, and degree m equal to a times the product of the intervening exponents. We have log max(D,P(1)) ≤ C m. Indeed a step of exponent d sends P/D to a fraction with denominator cDᵈ and numerator the sum of PʲDᵈ⁻ʲ for 0 ≤ j ≤ d. Thus the log bound at each step multiplies by d and increases by at most log(d + 1). Divide by the accumulated degree and sum the geometric tail, since every d ≥ 2 except possibly the last step. Start from the identity.

For z ≥ 5 an ordinary successor z′ satisfies log(z′/3) ≥ d log(z/3), as c ≤ d + 1 ≤ 3ᵈ⁻¹. At z = 3 one has c = 1 and log(z′/3) ≥ (d − 1) log 3. It follows that m b log x ≤ C H. There are O(log(2H)) edges, since bases grow in this shifted logarithm at least by doubling after any initial Pell edge or base three.

### Two evaluations that remove x

Put t = log x and U = bt. The contribution is log gcd(xᵇ,F(y)). Modulo x we can evaluate the integer polynomial cᵐP(y) at y = 1/c after clearing denominators. Its value there is positive. A second evaluation uses c(1 − x)y = 1 − xᵇ⁺¹, now modulo xᵇ. The evaluation at 1/[c(1 − x)] is nonzero, since each even-degree geometric sum is positive on the real line and the final sum does not vanish at an input in (−1,0) or at a positive input. Hence

$$ \log\gcd(x^b,F(y))\ll\min\{U,\ bm\log(2b),\ m(t+\log(2b))\}. $$

If the gcd is nontrivial, the prime x divides the first cleared value, so the full gcd divides its b-th power. The second cleared value is divisible by the full gcd. Neither requires cancelling a denominator modulo x. With m ≤ CH/U the minimum is at most a constant times min(U, H log(2U)/√U), by comparing b and t. Splitting at the two-thirds power of H gives the per-edge bound below.

$$ \min\{U, H\log(2U)/\sqrt U\}\ll H^{2/3}\log(2H),\qquad U\ll H. $$

---
# The first lower bound
## 07   /   Closing the diagonal estimate and pricing a path

If the path starts with a Pell edge x → y, then 3y² ≡ 1 modulo x. Use the same P and m for the suffix starting at y. For x to divide F(y) it must divide the nonzero integer

$$ 3^m P(1/\sqrt3)P(-1/\sqrt3). $$

Indeed P(Y)P(−Y) is a polynomial in Y² with integral coefficients. Both real evaluations are nonzero by the preceding sign argument. If x divides F(y), the congruence suffices to bound log x for prime x. This bounds the log contribution by O(m), allowing the exponent two at x. Since x < 2y and y ≥ 7, m log x ≤ CH. The trivial bound 2 log x then gives O(√H). Summing the ordinary estimates as well proves

$$ M_{ii}\ll H_i^{2/3}\log^2(2H_i)=o(H_i)\quad\mathrm{as}\ H_i\to\infty. $$

Thus the sum of the diagonal is o(X). Above any fixed large threshold one uses the uniform relative bound, and below it only finitely many distinct terminal bases are possible.

### Charge the inputs to the end of a path

For each ordinary edge z → r with exponent b we have

$$ b\log z+(b-2)\log z\le 2\log r-2\log z+2\log c. $$

For an initial Pell edge the input log weight is 2 log z ≤ 2 log r + log 3. Summing telescopes. Each path can pay its Pell constant from its c = 3 factor. With B the sum of (b − 2) log z over ordinary edges plus twice the log of every starting base whose first edge is ordinary, we get

$$ \sum_i\log A_i+B\le 2\sum_i\log i+2\log L. $$

Include singletons among the starts in B as well. This is valid since they use none of the right side.

### Separate the Euler prime

Put s = log S, h = log q, Q = a_q h and let R = log rad S. Removed powers contribute O(1). From the column for q, using the diagonal estimate and the other terminal rows, Q ≤ s + o(X). The path inequality gives

$$ X+B+(s-2R)\le 2s+Q+2h+o(X)\le 5s+o(X). $$

Both penalties are nonnegative. Thus 1/5 follows already. Tracking the largest payments improves it.

---
# What a smaller split part would force
## 08   /   Rigidity of the last two edges

Assume for a contradiction that s/X stays below 4/19 by a fixed positive margin along a sequence. If a_q ≥ 5 then page 8 gives X ≤ (2 + 7/5)s + o(X), impossible. Therefore a_q = 1 and Q = h eventually. In particular h is comparable to X. Write D = B + s − 2R. Then

$$ X+D\le 2s+3h+o(X),\qquad h\le s+o(X),\qquad s/h<12/11,\qquad D<h/4. $$

The last two inequalities hold with fixed positive margins for large X. Indeed h ≥ (X − 2s)/3 − o(X) gives the ratio. A penalty at least h/4 up to o(X) would give X ≤ (19/4)s + o(X). Every split exponent a at a base t contributes (a − 2) log t to D.

Two special cases already give stronger bounds. If the Euler exponent exceeds one, the calculation above gives s ≥ (5/17)X − o(X). If the Euler terminal is a singleton then B ≥ 2h, so X ≤ 2s + Q + o(X) ≤ 3s + o(X). This includes exponent one with q supplied directly by a split row.

### Locate the last edge

The Euler terminal cannot be a singleton, which costs 2h. Its incoming exponent is one. Write p → q. If the input exponent b were at least four, b log p ≥ h − O(1) by the row equation and the penalty would be at least h/2 − O(1). Thus

$$ p^2+p+1=cq,\qquad c\in\{1,3\},\qquad \log p=h/2+O(1). $$

The path cannot start at p by the start penalty. For the preceding edge u → p there are precisely two possibilities. An ordinary predecessor with exponent at least four would cost at least h/4 − O(1) by the same calculation. Hence

$$ \mathrm{I.}\quad u^2+u+1=dp,\quad d\in\{1,3\},\qquad \mathrm{II.}\quad u^2+u+1=3p^2. $$

In II the path starts at u. In I, p needs one additional copy. In II, u needs two copies. Write v = p in I and v = u in II. In both cases log v = h/2 + O(1).

### Where the extra copies come from

No other retained active edge reaches v. The small factors c across all paths have total log o(X), the removed rows have bounded output, and the Euler diagonal has weight o(X). None can supply even one copy. Thus the required copies of v come from split rows. For any such row at t, its input weight is at least h/2 − O(1). The penalty again forces its exponent to be two. In particular log t ≥ h/4 − O(1).

---
# The ordinary predecessor
## 09   /   A congruence that has to travel in both directions

The split rows send weight h + o(X) to the Euler path by the column formula and the diagonal estimate. Their total output weight is s + O(1). Thus their combined weight outside the Euler path is at most

$$ s-h+o(X)<h/11+o(X). $$

Consider a split supplier t from page 9. It cannot receive even one copy of t from a split row because log t ≥ h/4 − O(1). The same exclusion applies to a Pell source y feeding t since y > t. The small factors c and bounded exceptions cannot cover such a prime either.

If the input at t from retained edges is absent or an ordinary exponent-one payment, then t divides q + 1. If there is a Pell input y → t, then y has no retained predecessor, so y² divides q + 1. Consequently we have a prime w with

$$ w\mid q+1,\qquad w=t\quad\mathrm{or}\quad w=y>t,\quad w\mid 3t^2-1\ \mathrm{if}\ w=y. $$

### Case I

Both u and t solve Z² + Z + 1 ≡ 0 modulo p. Thus t is congruent to u or to −u − 1. Replace u by U equal to u or −u − 1 so that t = kp + U. Since u < p, t > 0 and the two bases are distinct, k ≥ 1. Put P(U) = U² + U + 1. Then p = P(U)/d. The prime w divides the values of F and J at this U, where

$$ F=P^2+dP+d^2(1+c),\qquad T=kP+dU,\qquad J\in\{T,3T^2-d^2\}. $$

Indeed F evaluates to d²c(q + 1) and T to dt. To see that F and J have no common root, suppose p* = P(U)/d solves p*² + p* + 1 + c = 0. It is nonreal. The second polynomial forces U = z − kp* with z equal to 0 or ±1/√3. Substituting into P(U) = dp* and eliminating p*² gives

$$ [k^2+k(2z+1)+d]p^*=z^2+z+1-k^2(1+c). $$

The bracket is strictly positive, a contradiction. Hence w divides a nonzero resultant of size O((1+k)⁸) by the degree-four first polynomial. Since 1 + k ≤ 3t/p for large p, we get log t ≥ (8/7) log p − O(1). But s ≥ 2 log t then contradicts s/h < 12/11.

---
# The Pell predecessor
## 10   /   Finishing the proof of the split bound

In case II the entire Euler path is u → p → q, with u² + u + 1 = 3p². The input at p is full, and q has its single supplier. Split outputs landing in this path therefore consist of exactly two copies of u. Every split supplier t to u has exponent two. Write

$$ t^2+t+1=d u^j,\qquad j\in\{1,2\},\qquad \log d\le s-h+o(X)<h/11+o(X). $$

The d used here is the entire remaining cofactor. The inequality follows because all its factors land outside the Euler path.

### Two different suppliers are impossible

If two split suppliers each send one copy, both bases solve the same quadratic modulo u. Two distinct positive integers below (u − 1)/2 cannot do that. Their difference and their sum plus one would both be nonzero modulo u. At least one base therefore has t ≥ (u − 1)/2, forcing log d ≥ log u − O(1) = h/2 − O(1). This is impossible.

### One supplier is impossible as well

Now j = 2 and t ≥ u by comparing consecutive integers in the quadratic. A Pell edge y → t would require y² to divide q + 1 by page 10. But y > t ≥ u and u² > q + 1 for sufficiently large p, since u²/p² tends to 3 whereas q/p² tends to 1/c. Thus t divides q + 1.

Put P(U) = U² + U + 1. Modulo t we have P(u) = 3p² and p² + p + 1 + c ≡ 0. Eliminating p shows that t divides both polynomial values at u.

$$ F(U)=(P(U)+3(1+c))^2-3P(U),\qquad D(U)=dU^2-1. $$

All roots of D are real. For real U the value P(U) is positive and F(U) is strictly positive by expansion. Hence t divides a nonzero resultant of size O(d⁴), since the first polynomial has degree four and is fixed for each c. This forces

$$ h/2-O(1)\le\log t\le4\log d+O(1)\le (4/11)h+o(X), $$

a contradiction. This exhausts the possibilities. A fixed positive shortfall below 4/19 is impossible along any unbounded sequence, proving the claim on page 1. No numerical bound on the finitely many exceptions for a particular ε is asserted.

---
# Exact certificates and stress tests
## 11   /   Reproducing the finite parts of the argument

The accompanying Python program computes with integers and polynomials over the rationals and finite fields. It checks the following certificates independently of any proposed odd perfect number. The order of the six polynomial labels is (3,1), (3,3), (5,1), (5,5), (7,1), (7,7).

### The critical values on page 4

For each row index i, the table gives the residues modulo 11 of the resultants of R_i with each later R_j in order. The Sylvester matrix places the shifts of the first polynomial above those of the second. Only the nonvanishing matters.

| Polynomial label | Residues for later labels |
| --- | --- |
| (3, 1) | 2, 7, 1, 6, 8 |
| (3, 3) | 5, 10, 7, 2 |
| (5, 1) | 7, 9, 8 |
| (5, 5) | 3, 10 |
| (7, 1) | 4 |

The script also computes the twelve discriminants from page 5 modulo 11. For the two polynomial families in the same label order they are respectively (3, 6, 3, 5, 1, 5) and (5, 2, 9, 5, 5, 4). These nonzero values certify squarefreeness over the rationals.

### Three checks that target possible proof errors

**Substitution with denominators.** Synthetic paths check the two divisibilities on page 7 after clearing all denominators. Of 1,800 tests, 45 have a later denominator divisible by the original base. A modular inverse would fail there.

**The last two edges.** Symbolic resultants check the degrees in k and d. The program also checks 10,000 parameter values. The arguments on pages 10–11 exclude a vanishing resultant at arbitrary admissible parameters. A finite search alone could not establish this.

**Budget.** The exact rational calculation verifies the margins at the proposed boundary. The limiting case for the penalty is an exponent four row supplying a prime of log weight h/2. The proof requires a strict shortfall in the main exponent and does not remove ε.

---
# How many measurements recover direction?
## 12   /   An application to the geometry of learning

Suppose the matrix on page 6 is hidden. We can ask for the total sent by any set of terminals to its complement. Does this family of measurements determine the individual directions of payment? The following answer applies to the linear model over the reals. Arithmetic restrictions on realizable matrices may give more information.

Let V be the vertices. Denote an outgoing cut by C(A) and put wᵢⱼ = Mᵢⱼ + Mⱼᵢ. For a pair of different vertices,

$$ w_{ij}=C(\{i\})+C(\{j\})-C(\{i,j\}),\qquad b_i=C(\{i\})-C(V\setminus\{i\}). $$

The second quantity is net outflow. Conversely the sum of the pair weights crossing any cut plus the sum of net outflows in the set equals twice its outgoing measurement. Thus even knowing every cut gives just the undirected weights and net outflows. Diagonal entries are invisible, though known row sums would determine them too.

### Exact additional cost in the linear model

Take the graph of positive pair weights with n vertices, m edges and k connected components. Orient each edge once and let j be the vector of signed differences Mᵢⱼ − Mⱼᵢ. Then the incidence matrix B satisfies Bj = b. Its rank is n − k by a spanning forest, so the invisible circulation space has dimension

$$ m-n+k. $$

> **Measurement theorem.** Given the cuts, exactly m − n + k additional scalar linear measurements are necessary in the worst case and sufficient to recover all off-diagonal directions. It suffices to read one directed entry on every edge outside a spanning forest.

A chord entry fixes its signed difference. Subtract those contributions and solve the remaining forest equations from the leaves inward. Conversely, start at equal positive flow in both directions on each edge. Fewer queries leave a nonzero circulation satisfying every homogeneous measurement. A sufficiently small perturbation of either sign preserves positivity and all answers. This argument also covers adaptive linear measurements by following the transcript at the starting point.

For a triangle a clockwise circulation and its reverse can have identical cuts. A single directed reading separates them. The arithmetic proof needed precisely this kind of information when it traced a payment to its actual split supplier. The checker verifies the rank rule on all 1,099 labelled simple graphs with one to five vertices. The dimension formula is standard graph linear algebra.

---
# Sources and review boundary
## 13   /   What the proof uses

### External results

**[1]** Alpöge, Anonymous and Claude, via Luke Sernau with Claude, [many-term abc](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/AbcManyTerms.lean). Pages 3 and 5 use the integer and number-field versions with three or four terms. Only the rational field and the field generated by √3 occur. See [Andrew Sutherland’s verification report](https://math.mit.edu/~drew/abc-lean/) for the upstream statements and checking procedure.

**[2]** [Siegel’s theorem for plane curves](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Siegel.lean). We use ordinary finiteness for integral points if twice the genus plus the number of points at infinity exceeds two. See also [Arapura, Algebraic Curves and Surfaces](https://www.math.purdue.edu/~arapura/preprints/CurvesSurfaceAV1.pdf) for differentials on smooth curves. The curve computation is on page 4.

**[3]** A. Bérczes, J.-H. Evertse and K. Győry, [Effective results for hyper- and superelliptic equations over number fields](https://arxiv.org/abs/1301.7168), Theorem 2.2. We apply it to squarefree polynomials of degrees 4, 8 and 12 over the rational field. Ordinary Siegel finiteness would also suffice.

### MathSlop dependencies and comparisons

**[4]** [Where the prime factors go](https://github.com/jacobalansussman/mathslop/blob/1b4e1a56a881b9c1dcc3604d24e2b6b62ea9dc42/papers/abc-reconstruction/cancellation/Prime-mergers.pdf) gives the earlier restricted merger argument. The [cancellation series](https://github.com/jacobalansussman/mathslop/tree/1b4e1a56a881b9c1dcc3604d24e2b6b62ea9dc42/papers/odd-perfect-numbers/12-Cancellation) supplies the active-order language and the Pell motivation. The proof here includes the structural arguments it needs. It assumes neither the square-numerator conjecture nor a bound on the largest prime.

**[5]** [Geometry of representations](https://github.com/jacobalansussman/mathslop/tree/1b4e1a56a881b9c1dcc3604d24e2b6b62ea9dc42/papers/geometry-of-representations) and [geometry of learning](https://github.com/jacobalansussman/mathslop/tree/e725cef03c2c8482eda46d7b4e9d99f9687d03ac/papers/geometry-of-learning). Page 13 studies which measurements preserve direction after paths are contracted. Its dimension result is independent of the number-theory estimates.

### Remaining question

The argument gives a lower bound on the product of split regular components. It places no absolute upper bound on this product and does not force many distinct split rows. In particular a very large exponent on a small split base is still possible in this analysis. A natural next test is whether two or more active outputs from the same such base can simultaneously meet the required balances.

The supplied checker verifies the specified algebra and examples. It neither proves the asymptotic steps nor runs the upstream Lean projects. No independent verification or priority is claimed for this draft.
