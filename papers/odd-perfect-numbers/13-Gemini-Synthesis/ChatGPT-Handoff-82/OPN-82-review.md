# Independent review of Handoff 82

**Decision for the paper.** Keep the single paper. Put the $5/16$ prime bound first. Present the graph results with separate statements for unconditional arithmetic, conditional graph counts and formal verification. The new split-row certificate is a particularly good example of reusable work. Hold the claim that every assignment has been kernel-verified.

I checked [MathSlop at 4e945c99fe](https://github.com/jacobalansussman/mathslop/tree/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/13-Gemini-Synthesis) and read the accompanying Handoff 82 at 4a2b32a9e8. I matched the fetched bytes against Git blob identifiers. I did not have the original Colab files for a separate SHA-256 comparison or a Lean installation to repeat the two builds. The attached checker is independent Python code. The attached Lean patch applies to the public checkout and still needs compilation. Neither repository was modified.

## 1. What changed

| Item | Independent finding |
|---|---|
| [V79 integration](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/13-Gemini-Synthesis/lean/V79Unconditional/Main.lean) | The new declaration imports [upstream abc](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC/Effective/Main.lean) and V79. It constructs the needed positive multiplier, specializes at $1/1000$, and discharges `ABC1001`. The final type quantifies over every positive odd perfect natural number and every prime divisor. No abc parameter remains. [The separate 4.34.1 receipt](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/13-Gemini-Synthesis/lean/V79-UNCONDITIONAL-RECEIPT.log) reports successful build and replay. |
| [Graph](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/13-Gemini-Synthesis/lean/OddPerfect/Paper/CycleRank73c.lean) | The improved count and the independent-set implication are useful. The former takes `hk` with a free `Pmax`. The latter assumes an edge count encoding independence of the ordinary degree-two vertices with no reciprocal neighbors. Review the arithmetic supplying each premise separately. See §2. |
| [Digraph](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/13-Gemini-Synthesis/lean/OddPerfect/Paper/UniversalDigraphEngine.lean#L671) | The new boundary algebra is useful. The recurrence still counts contributions from absent edges. Section 3 gives a counterexample to the tree interpretation and a repair. |
| [A19 and A34](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/13-Gemini-Synthesis/A19_AND_A34_COMPLETE_PUBLICATION_PROOFS.md) | The earlier residue and $(5,2)$ objections are addressed. The proofs are written mathematics, with selected formal components. Separate qualitative finiteness from effectivity, and specify the domain of rational maps. See §4. |
| [Split rows](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/13-Gemini-Synthesis/lean/OddPerfect/Paper/BSplit24Final.lean#L223) | All 607 certificate nodes passed independent exact replay. The formal conclusion is $4\le N.\mathrm{splitRowCount}$ for every [`OPN24` structure](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/13-Gemini-Synthesis/lean/OddPerfect/Paper/BSplit24Core.lean#L33). The structure includes abundancy, closure and column budgets. A small additional adapter should construct it from the ordinary integer factorization and perfectness. |

**Scope of the split statement.** Here “split” means that the row sum is composite. A single prime power such as $\sigma(3^4)=121$ qualifies. Avoid paraphrasing this as four rows with at least two different targets. The transfer to actual integers is mathematically direct. Take the prime factors and their exponents. Multiplicativity gives the abundancy equation. An odd factor of an ordinary row belongs to the support by $\sigma(N)=2N$. Since $\alpha$ is odd, $Q+1\mid\sigma(Q^\alpha)$, so the Euler closure and the column inequalities follow as well. This last construction is absent from the formal statement.

**Reproducibility.** The nested `lean/OddPerfect/Paper` directory has 12 modules. Add 12 other modules from its grandparent `lean`, taking the nested version whenever a basename is duplicated. Add [the separate V79 file](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/lean/transfer/src/MultiplierTransferOddPerfectV79.lean) to obtain 25 modules and 12,404 lines, including 2,606 lines for the eight split modules. Four older duplicate filenames should be moved aside or explicitly excluded. The 88 names and source positions match the [4.37.1 receipt](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/13-Gemini-Synthesis/lean/COLAB-AUDIT-RECEIPT.log). I counted 254 more audit commands in V79 and three repeats in the bridge. The receipt contains the 88 individual outputs and summarizes the others. Publish a staging script or two pinned Lake projects with the exact import paths, manifests and raw replay output. The single-toolchain build needs a copy of V79 under `V79Unconditional` as well.

## 2. Reply to the two objections to $46c-28$

**I stand by the local mechanism.** The central-modulus test described in [the synthesis](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/13-Gemini-Synthesis/OddPerfect_Flagship_Paper_2026.md#L73) is a different calculation. The second objection counts a possible seven-position block that the earlier boundary argument was designed to exclude. Below is a direct proof for review, with the inherited inputs identified. I also obtain the stronger candidate $\omega(N)\le40c-24$ by using the terminal one-way edge. Neither constant is claimed as a completed Lean proof.

Use [the prime graph conventions](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/12-Cancellation/prime-graph/Prime-graph.tex#L45). Let $S_x=1+x+\cdots+x^{a_x}$, $n_x=a_x+1$ and $h_{xy}=v_y(S_x)$. Work on distinct ordinary degree-two vertices, avoiding 3 for the one-way argument. At an interior reciprocal vertex, the two incoming valuations split as $(1,a_x-1)$. For $a_x\ge4$ write L or R according to which side supplies $a_x-1$.

### 2.1 The missing modulus is the predecessor's square

Take LR at consecutive vertices $x,y$ of exponents at least four, both of prime length. Reflect the path if necessary so $x>y$ (reflection exchanges L and R and reverses their order). Write the path as $u,w,x,y,z$. Both payments between $x$ and $y$ are one. We need a split at $w$, and allow one endpoint variant below.

Put $a=a_x$ and write $S_x=w^h y$. The split at $w$ gives $h=1$ or $n_w-2$, so $(h,n_w)=1$. Since $1<y<x$ and $n_y$ is prime, the order of $y$ modulo $x$ is $n_y$. Now $w^h y\equiv1\bmod x$ and $w^{n_w}\equiv1\bmod x$. Thus the order of $w$ is also $n_y$, whence $a_w\ge4$. Since $w$ pays $a-1$ to $x$, the [mutual large payment exclusion](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/12-Cancellation/prime-graph/Prime-graph.tex#L72) forces $h=1$. The proof of that exclusion uses only lower bounds of $a_x-1$ and $a_w-1$ on the two payments, with another factor in each row.

Consequently $u$ pays at least two to $w$. By the [two-output lemma](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/12-Cancellation/prime-graph/Prime-graph.tex#L57), $u^{n_u}\equiv1\bmod w^2$ and $w\nmid n_u$. The two exact rows give
$$
S_w=u^i x^{a-1},\qquad x^{a+1}=1+(x-1)wy .
$$
Compute $S_w^{(a+1)n_u}$ twice **modulo $w^2$**. The geometric sum gives $1+(a+1)n_u w$. The factored row gives $1+(a-1)n_u(x-1)wy$. Cancelling $n_u$ after dividing by $w$ yields
$$
w\mid D,\qquad D=(a-1)(x-1)y-(a+1).
$$
Yet
$$
0<D<(a-1)x^2\le x^{a-1}<w,
$$
because $a\ge4$, $x\ge5$, $y<x$ and $wy=S_x>x^a$. The middle bound follows by induction from $a-1\le5^{a-3}$. This is the contradiction. No step requires $y^{n_y}\equiv1\bmod x^2$. Lifts of a condition modulo $x^2$ or $y^2$ do not address the valuation at $w$.

**Endpoint variant.** If $w$ has only one incoming neighbor $x$ and two outputs, then $h=a_w=n_w-1$, still coprime to $n_w$. The order argument still forces $a_w\ge4$. Mutual large payments already give a contradiction, without using $u$.

### 2.2 The actual position count

Take 11 consecutive reciprocal vertices. By [the splitting and order lemmas](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/12-Cancellation/prime-graph/Prime-graph.tex#L65) positions 2 through 10 split, positions 3 through 9 have prime length, and at positions 4 through 8 the neighboring lengths agree. Thus **3 through 9** alternate between two distinct even exponents $A>B$. If $B=2$, the [square proof](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/12-Cancellation/prime-graph/Prime-graph.tex#L146) applies to an internal square in positions 4 through 8. For $B\ge4$, RL is excluded by mutual large payments, and LR by §2.1. Reflect so that all seven are L.

| Exponents at positions 3 through 9 | Positions used for $x,y,z,t,u,v,f$ |
|---|---|
| $A,B,A,B,A,B,A$ | $3,4,5,6,7,8,9$ |
| $B,A,B,A,B,A,B$ | $2,3,4,5,6,7,8$ |

In the second row we must **prove** the starting comparison without assuming position 2 has exponent $A$. In both rows $y,z,t,u,v,f$ are left-fed of exponents $B,A,B,A,B,A$. Since $x$ splits, $S_y=x^h z^{A-1}$ with $(h,n_x)=1$. If $z$ had order one modulo $y$, so would $x$, and both could supply at most one unit to $y$, impossible. Thus the orders of $x,z$ modulo $y$ both equal $A+1$. Hence $A+1\mid n_x$, $a_x\ge A$ and $y\equiv1\bmod 2(A+1)$. Since $x$ pays $B-1$ to $y$, mutual large payments force $h=1$.

The predecessor $w$ of $x$ therefore supplies at least three to $x$. We have $x^3\mid S_w$, $x\nmid n_w$ and $S_x=w^i y^{B-1}$. Put $T=y^{B+1}$ and $d=B-1$. Then $T\equiv1\bmod x$ and
$$
[T^d(1-x)^{B+1}]^{n_w}\equiv1\bmod x^3 .
$$
The bracket has order dividing both $x^2$ and $n_w$, hence is 1 modulo $x^3$. For $x>(B+2)^2$ the [quadratic lift (4)](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/12-Cancellation/prime-graph/Prime-graph.tex#L87) gives
$$
d^2T\equiv d^2+(B^2-1)x+B(B+1)x^2\bmod x^3.
$$
The representative lies strictly between $d^2x^2$ and $x^3$, so $T>x^2$. For smaller $x$ use $y>2(A+1)$. This proves $x<y^{(B+1)/2}$ in both rows of the table.

Now $S_y,S_z,S_t,S_u,S_v$ are exactly $xz^{A-1},yt^{B-1},zu^{A-1},tv^{B-1},uf^{A-1}$. The [comparisons, Padé divisibilities and spacing argument](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/12-Cancellation/prime-graph/Prime-graph.tex#L122) require only those rows, the specified incoming payments, the initial comparison and $y,t,v\equiv1\bmod 2(A+1)$. The case $B=4,A=6$ contradicts the cubic test at $t$. For $B=4$, $A=8$ is excluded by primality of $A+1$, and $A\ge10$ would force $A\le2B=8$ by (7) and the following argument. For $B\ge6$ the fifth-power tests give $t,v<A(A+1)/2$, contradicting the spacing in (8). Thus a reciprocal path has at most ten vertices. Opposite one-way arrows would isolate an interval with no entrance or no exit, so orient all one-way edges forward. The [one-way lemma](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/12-Cancellation/prime-graph/Prime-graph.tex#L161), with the [repaired $j=1$ case](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/13-Gemini-Synthesis/lean/PrimeGraphJ1Patch.lean#L93), leaves at most four more vertices. This is **$10+4=14$**. With $V\le4c$ marked vertices and $M\le3c-2$ paths, $V+14M\le46c-28$.


### 2.3 A further proposal using Gemini's endpoint observation

**Candidate refinement.** If a one-way edge occurs, orient all such edges forward by strong connectivity. Consider the reciprocal prefix ending at the **tail** of the first one-way arrow. If it has at least nine vertices take its last nine and number them 1 through 9. Vertex 9 receives its entire exponent from 8 and has two outputs. This changes one input to the ordinary trimming proof.

* Positions 2 through 8 split. Positions 3 through 7 have prime lengths as before. Position 8 also has prime length. Indeed the prime-square argument at 8 needs coprimality of the payments to 7 and 9 with their respective lengths. The payment to 9 is $a_9=n_9-1$, automatically coprime. Here and below numerical subscripts designate positions.
* Positions 4 through 7 therefore force alternation on **3 through 8**. Four central positions suffice for the square case. For $B\ge4$, the six positions have one orientation, by §2.1 including the endpoint variant.
* At vertex 8 the two neighbors both have order $n_7$ modulo the prime at position 8. Indeed the payments to 7 and 9 are coprime to their lengths, $n_7$ is prime, and order one for both is impossible. Thus $n_7\mid n_9$, so $a_9\ge4$. If 8 were right-fed then 8 and 9 would exchange large payments. Consequently the six positions are all left-fed.
* If position 3 is low, apply the second row of the table in §2.2 using positions 2 through 8. Every input is available.
* If position 3 is high, write positions 3 through 9 as $x,y,z,t,u,v,f$ with exponents $A,B,A,B,A,B,a_f$. Now $A+1\mid n_f$ and $a_f\ge A$. The rows through $u$ are unchanged. At $v$ we have **$S_v=u f^{a_f}$**. Since $f^{a_f+1}\equiv1\bmod v$, this gives $u\equiv f\bmod v$. But $f^{a_f}=S_v/u<2v^B/u<v^B$, so $f<v$. For $B\ge6$, or $B=4,A\ge10$, the shifted comparison (7) gives $u<v$. Explicitly, the lift at $z$ gives $z<t^{(B+1)/2}$. From $S_t=zu^{A-1}>t^B$ and $S_u=tv^{B-1}>u^A$ one obtains $v^{B-1}>u^{A-2(A-1)/(B-1)}\ge u^{B-1}$. This forces $u=f$, impossible for distinct path vertices. For $B=4,A=6$ use the original cubic contradiction at $t$, which needs no row at $v$.

Hence the reciprocal prefix before a one-way edge has at most **eight** vertices. The one-way lemma leaves the head and at most three later vertices. If there is no one-way edge, §2.2 gives ten vertices. In either case $P_{\max}\le12$, giving the proposed
$$
\boxed{\omega(N)\le 4c+12(3c-2)=40c-24.}
$$
This depends on the original local arithmetic and the new endpoint analysis. Review §2.3 separately so that a problem here would not affect §2.2. The patch includes a proposed Lean proof of the modular obstruction assuming the input congruences and size bounds. It awaits compilation.

**Separate result for few reciprocal pairs.** Keep Gemini's $5c-3+3r_{\rm rec}$ estimate. It can be much stronger in that regime. Its proof uses an independent set of degree-two vertices with no incident reciprocal pair. A directed edge within that set would give $S_p=y^{a_y}$, a square. The exceptional odd-base, odd-length Nagell–Ljunggren square $S_3=11^2$ would require 11 in this set despite $S_{11}=133=7\cdot19$. Combine the two bounds by taking the minimum after verification. An extremizer in a larger class of abstract digraphs does not establish arithmetic sharpness.

## 3. A concrete test of the repaired recurrence

Both `E_rec` and `E_rec_bdy` still sum over every pair, including $e_{uv}=0$. For the boundary version take
$$
h=(3,4),\quad d=(4,2),\quad e=\begin{pmatrix}0&2\\0&0\end{pmatrix},
\quad q_{\rm out}=(4,8),\quad q_{\rm in}=(12,0),\quad s_{\rm in}=\varepsilon=0 .
$$
These satisfy the displayed balance and nonnegativity conditions. With $\eta=1/4$ and $E_0=-h$ both recurrences give $E_1=(-3,1)$ within the cap.

| Second step | $E_2$ | Cap |
|---|---|---|
| Current all-pairs sum | $(-2,2)$ | Exceeded |
| Restrict to actual incoming edges | $(-3,1)$ | Satisfied, and fixed thereafter |

The extra 1 at vertex 2 comes from an absent self-edge. This is a counterexample to using the current iteration as an actual tree witness. It does not refute the formal lower bound for the defined sum. Restrict the update to $e_{uv}>0$. The lower-bound proof already discards the absent edges, so this repair leaves the conclusion intact. The attached patch edits both definitions and the accompanying proof steps. The Lean inequalities are over rationals. A generalization to real heights or an explicit limiting argument is still needed for logarithmic weights.

**A separate correction for §3.2 of the paper.** The cut difference being positive does not force positive incoming weight. For an actual OPN and a nonempty ordinary set $W$ with component product $M$, let $A$ and $B$ be the products of outgoing and incoming prime powers across the cut. Then $A/B=\sigma(M)/M\in(1,2)$ by internal cancellation. Since $A,B$ are positive odd integers, $B>1$ and both are at least 3. Taking complements handles sets containing $Q$. The lower bound is $\log 3$ for logarithmic weights and one for each directed edge count.

## 4. The algebraic proofs

**A19.** The revised residue proof resolves my earlier objection. After the irreducibility and even-degree ideal argument, the simple zeros of $P$ give residues $1/Q(\alpha)$. The double divisibility at the zeros of $Q$ makes $dP$ vanish there. The total residue is $[K_P:\mathbb Q(\zeta_n)]\mu(n)\ne0$ by squarefreeness. Ordinary Siegel suffices for qualitative finiteness on a fixed curve. For effective claims specify computable inputs, including the defining equations of the curve and the precise effective theorem used.

**A19-COR.** Keep the two-dimensional truncated Vojta dependency explicit. For an elementary cleanup, mark one-way endpoints first. Then the [FM51 Euler argument](https://github.com/jacobalansussman/mathslop/blob/4e945c99fedbdd16cd555fe25105322b3c6546f6/papers/odd-perfect-numbers/12-Cancellation/Mixed-branching-2026-12-23-FM51.md) bounds the remaining Euler neighbors by order, replacing 15 by $3\ell$ and 4 by $\ell-1$. There are at most $4(r+1)$ orders, each with fewer than $3\ell(\ell-1)$ eligible neighbors. If $Q=\ell$, use this Euler estimate for its suppliers. The ordinary column budget $\ell-1$ does not apply to $Q$ itself. In the forest step handle $B=\varnothing$ explicitly, or use $|A_{\rm int}|\le|B|$ throughout. The resulting bound is still $O_\ell(r+1)$, with the implied constant independent of $r$.

**A34.** The new conjugate-square argument addresses $(5,2)$, and the residual-curve argument excludes an unwanted linear component. I suggest a shorter route for the stated $\mathbb Q$-irreducible theorem. It also clarifies rational functions at their base points.

1. First find a decomposition over a number field as in the draft. Enlarge to a finite Galois extension $K/\mathbb Q$ and write the inner function $\psi=\sum_i b_i f_i$ in a $\mathbb Q$-basis of $K$, with $f_i\in\mathbb Q(w_1,w_2)$. Each $f_i$ is a linear combination of conjugates of $\psi$ by the trace-dual basis, hence algebraic over $\mathbb Q(R)$. Some $f_i$ lies outside $\mathbb Q(R)$, since otherwise $\psi\in K(R)$ and $g\circ\psi=R$ would give a rational right inverse to a degree-at-least-two map.
2. The field $\mathbb Q(R,f_i)$ is the function field of a curve dominated by the rational plane. Restrict to a general rational line on which $R$ is nonconstant and the map is defined generically. This embeds the field into $\mathbb Q(t)$. Ordinary Lüroth gives $\mathbb Q(R,f_i)=\mathbb Q(T)$, hence **$R=G(T)$ over $\mathbb Q$**, with $\deg G\ge2$. The outer degree can change. Only the lower bound matters. For effectivity one may enumerate rational decompositions until one is found.
3. The curve $\Phi_\ell(q)=G(t)$ is irreducible over $\mathbb Q(t)$ as a polynomial in $q$, since a factorization would persist after substituting $t=T(w_1,w_2)$. If geometrically reducible, every rational point lies in intersections of distinct conjugate components, a finite set. This bypasses the entire geometric reducibility classification for this theorem.
4. In the geometrically irreducible case use the draft's Riemann–Hurwitz calculation. When $\ell=5$, $\deg G=2$ and $G$ has one pole, that pole is rational. Move it to infinity. The quadratic polynomial's finite critical value is rational, whereas $\Phi_5$ has no rational critical value. Indeed a rational critical value $c$ would give a rational critical point $5(c-1)/(4c)$, and $4x^3+3x^2+2x+1$ has no root modulo 3. Thus all three critical fibers contribute two odd indices each and $2g-2+|q^{-1}(\infty)|=2$.
5. Specify $R$ on its domain of definition. At a rational point where $T$ is indeterminate but $R$ regular, restrict to a general rational line through the point and extend the resulting one-variable map to $\mathbb P^1$. Its limiting value $t$ is rational, possibly infinity, with $G(t)=R(w)$. Do not include spurious fibers from clearing denominators. Siegel on the normalization with the poles of $q$ removed now gives qualitative finiteness. For integer $q$, the other affine coordinates are integral away from a fixed finite set by the finite morphism to the $q$-line. A specified effective version gives a computable finite superset of the possible integers.

This proof uses only a rational descent and the ramification calculation after the basic critical-value analysis. The full symmetric monodromy result can stand separately. For the distinction between genus, poles and integral points see [Integral points on curves](https://link.springer.com/article/10.1007/s00209-022-03030-7).


## 5. Subgroup variance and the one-way problem

I did not find a published result matching the proposed subgroup variance in the searches I ran. The [classical Barban–Davenport–Halberstam variance](https://encyclopediaofmath.org/wiki/Barban%E2%80%93Davenport%E2%80%93Halberstam_theorem), [Lewko and Lewko's variational form](https://arxiv.org/abs/1111.6190) and [Bauer's restricted progressions](https://arxiv.org/abs/2201.11946) are relevant comparisons. The usual sum over residue classes does not automatically control a coherent sum of errors over a changing subgroup. Cauchy–Schwarz in a subgroup of size $\ell$ costs a factor $\ell$ in the squared error. Please define $V_{\rm sub}$ explicitly, including weights, centering, moduli, whether the subgroup or a maximum over cosets is used, and uniformity in $\ell$. I would delete “exact weakest standard analytic conjecture” pending a precise comparison.

**A different sufficient target for a fixed length.** Here $Q$ denotes a modulus scale. Let $\mathcal Q$ be a set of primes in $[Q,2Q]$ with $\ell\mid q-1$. Put $H_q=\{u\in\mathbb F_q^\times:u^\ell=1\}$. For $n\le Y$ set
$$
a_n=\sum_{q\in\mathcal Q}{\bf1}_{n\bmod q\in H_q},\quad
A_d=\sum_{d\mid n,\ n\le Y}a_n,\qquad B=Y/\log Q .
$$
Suppose $A_1\ll B$ and, uniformly in the moving band for each **fixed** prime $p$ and pair of distinct fixed primes $p,r$,
$$
A_p=A_1/p+o(B),\qquad A_{pr}=A_1/(pr)+o(B).
$$
Then $\sum_{n\le Y,\ n\ {\rm prime}}a_n=o(B)$ provided $\max_{p\le z,\ p\ {\rm prime}}a_p=o(B)$ for each fixed $z$. The small-prime condition is automatic for $\ell=o(Y)$. Every counted $q$ divides $p^\ell-1$, so $a_p\log Q\le\ell\log p$. In particular, if $Y=P^{x_1}$, $\ell=P^{e_1}$ and $x_1\ge e_1+2e_3$ for fixed $e_3>0$, this requirement holds.

To prove this set $L_z=\sum_{p\le z}1/p$ and $T_z(n)=\sum_{p\le z,\ p\mid n}1$ with prime summation. Expansion at fixed $z$ gives
$$
\sum_{n\le Y}a_n(T_z(n)-L_z)^2
=A_1\sum_{p\le z}(1/p-1/p^2)+o_z(B).
$$
Every prime above $z$ contributes $L_z^2$ times its weight. Divide by $B L_z^2$, take the upper limit in the scale, then let $z$ grow. This proves the assertion.

One-sided estimates suffice as well. For $z$ with $L_z>1/2$, the coefficient of $A_p$ in the expansion is $1-2L_z<0$ and that of $A_{pr}$ for $p<r$ is $+2$. Thus one needs only a lower bound $A_p\ge A_1/p-o(B)$ and an upper bound $A_{pr}\le A_1/(pr)+o(B)$ in addition to the total count and the small-prime condition.

The target concerns integers on subgroups and divisibility by one or two fixed small primes. It requires no variance estimate for primes in the source variable. The same reasoning works with nonnegative weights over multiple bands by incorporating them into $a_n$ and choosing the total normalization $B$ first. This is a **conditional reduction**. The fixed-divisor estimates themselves remain open here. A per-length little-oh estimate cannot simply be summed over a growing family without budgeting the errors. It is also necessary to check the passage from incidence count to the actual logarithmic $D_{\rm one}$ in each model.

## 6. Files and checks

Run `python3 OPN-82-checks.py /path/to/MathSlop` at the pinned public commit. The script verifies source counts and receipt positions, reads the literal Lean certificate, checks its table by integer arithmetic and independently replays each branch using exact fractions. It checks the recurrence counterexample, 21,168 LR size cases with three first-order expansions each, and the numerical counting identities. Finite checks do not prove the path bound.

| Certificate operation | Visited nodes |
|---|---:|
| Include or exclude a prime | 265 |
| Assign an exponent or Euler role | 44 |
| Lower abundancy contradiction | 249 |
| Upper abundancy contradiction | 46 |
| Column contradiction | 3 |
| **Total** | **607** |

The patch targets the public checkout before staging. It adds `lr_predecessor_obstruction` to the file containing the existing congruence helpers and restricts both digraph updates to genuine edges. Run `git apply --check OPN-82-lean.patch` from the checkout root. I verified that the patch applies and reverses cleanly. Compile the modified modules before treating any new Lean code as verified.

**Recommended next review.** First check the endpoint argument in §2.3 independently of the reciprocal proof in §2.2. Then run the modified Lean modules and test the two-vertex example. Publish an actual build layout and a statement of the subgroup problem that another number theorist can apply directly. None of these conclusions establishes general finiteness or nonexistence of odd perfect numbers.
