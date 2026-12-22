# Two-boundary square blocks and recursive parity cuts

21 December 2026 · TB4 · Research draft for independent review

## Status

Section 1 is an unconditional consequence of a hypothetical odd perfect number, using the strict one-third reciprocal-transfer theorem from SN3. Section 2 is an elementary matrix lemma applied to the reported root-transfer framework. Section 3 gives an exact abstract countermodel showing that root-cut conservation, parity, strong connectivity and all factor-two cut inequalities do not by themselves force a square cut. The countermodel is not an arithmetic divisor-sum network.

The square-numerator conjecture and odd-perfect-number nonexistence remain open. No novelty or Lean-verification claim is made.

## 1. Deleting the smallest regular component and the Euler component

Assume that

$$
N=p^a q^\alpha s
$$

is an odd perfect number, where (p^a) is a regular component, (a) is positive and even, (q^\alpha) is the Euler component, and (s) is the product of all remaining components. Thus (q\equiv\alpha\equiv1\pmod4), (s) is an odd square and the three displayed factors are pairwise coprime. For the intended application, choose (p^a) to be the smallest regular component.

Put

$$
k=v_p(\sigma(q^\alpha)),\qquad
\ell=v_q(\sigma(p^a)),\qquad
u=a-k,\qquad e=\alpha-\ell,
$$

and define the exact cofactors

$$
A_0={\sigma(p^a)\over q^\ell},\qquad
D_0={\sigma(q^\alpha)\over2p^k}.
$$

Exact exponent balance gives (0\le k\le a) and (0\le\ell\le\alpha).

### The two-boundary identity

The reduced abundancy fraction of the whole remaining square is

$$
\boxed{
{\sigma(s)\over s}={p^u q^e\over A_0D_0}
}
\tag{1}
$$

and the displayed fraction is in lowest terms. Consequently

$$
\boxed{A_0D_0\mid s,\qquad A_0D_0<p^u q^e<2A_0D_0.}
\tag{2}
$$

In particular, no matter how many components occur in (s), all uncancelled numerator mass is supported on the two external primes (p,q). The denominator is exactly the product of the two divisor-sum cofactors left after removing every copy of the opposite external prime.

To prove (1), write

$$
\sigma(p^a)=q^\ell A_0,qquad
\sigma(q^\alpha)=2p^kD_0.
$$

Neither (p) nor (q) divides (A_0D_0). From multiplicativity and (\sigma(N)=2N),

$$
{\sigma(s)\over s}
={2p^aq^\alpha\over\sigma(p^a)\sigma(q^\alpha)}
={p^{a-k}q^{\alpha-\ell}\over A_0D_0}.
$$

This proves lowest terms. A reduced abundancy denominator divides the integer, so (A_0D_0\mid s). Since (s) is a nontrivial proper divisor of a perfect number, (1<\sigma(s)/s<2), proving (2).

### A uniform residual-exponent floor

The SN3 reciprocal theorem gives

$$
\boxed{3k\ell<a\alpha.}\tag{3}
$$

It follows that

$$
\boxed{{u\over a}+{e\over\alpha}>{2\over3},\qquad
\max\left({u\over a},{e\over\alpha}\right)>1-{1\over\sqrt3}.}
\tag{4}
$$

Indeed, for (x=k/a,y=\ell/\alpha\) in ([0,1]), (xy<1/3) implies (x+y<4/3). Also (x,y\ge1/\sqrt3) is impossible. Equivalently, cancellation through the pair cannot erase more than one third of the combined normalized exponent mass. At least one external component retains more than (42.26\%) of its exponent in the numerator of the square block.

There is also the integer size consequence

$$
\boxed{(p^u q^e)^3>\min(p^a,q^\alpha)^2.}\tag{5}
$$

For example, if (p^a\le q^\alpha), then the left base is at least
(p^{a(2-k/a-\ell/\alpha)}), and the exponent in parentheses is greater than (2/3). The other ordering is symmetric.

Equations (1)–(5) are a two-label compression of every simultaneous cancellation inside (s). They avoid a product over shared internal primes. They do not yet contradict (2).

## 2. Reapplying parity recursion to root cuts

This section uses only the following data from a root-transfer reduction. Let (R) be a finite set of root primes, let (r_E\in R) be the root whose subtree contains the Euler prime, and let (M_{ij}\) be the nonnegative integer exponent sent from source-root subtree (j) to target root (i). The row sum is the exponent (a_i) of root (i). Every (i\ne r_E) considered below is a regular root, so (a_i) is even.

For nonempty (U\subseteq R\setminus\{r_E\}), define

$$
I_i(U)=\sum_{j\notin U}M_{ij},\qquad
\operatorname{In}(U)=\prod_{i\in U}i^{I_i(U)}.
$$

Because (a_i) is even,

$$
I_i(U)\equiv\sum_{j\in U}M_{ij}\pmod2.\tag{6}
$$

Therefore (\operatorname{In}(U)) is a square exactly when every row of the principal submatrix (M[U]) has even row sum.

### Parity-cut dichotomy

Exactly one of the following alternatives holds.

1. There is a nonempty (U\subseteq R\setminus\{r_E\}) for which (\operatorname{In}(U)) is a square.
2. Every nonempty principal submatrix (M[U]) has a row of odd sum. In this case one may recursively delete such a row and obtain an ordering (r_1,\ldots,r_h) of (R\setminus\{r_E\}) such that, for every suffix (U_j=\{r_j,\ldots,r_h\}),

$$
\sum_{v\in U_j}M_{r_jv}\equiv
\sum_{v\notin U_j}M_{r_jv}\equiv1\pmod2.\tag{7}
$$

The second congruence follows from the even full row sum. Thus every deleted row has two distinct parity-visible transfers, one into the current obstruction and one into what has already been removed, including the Euler root. In particular there are at least (2h) odd entries among these rows. This bound is uniform in the prime sizes, matrix entries and number of roots.

This is the direct recursive-ATG transfer. If the desired square cut is absent, the obstruction itself has a hereditary elimination ordering and expands into two parity witnesses per stage. Counts remain integers throughout. No reduction to characteristic two is used for the exponent ledger; reduction modulo two is used only after exact counts are retained.

## 3. Why the parity expansion still needs divisor-sum arithmetic

The following three-root system is an exact countermodel to an inference from the abstract root-cut rules alone. Use root primes (3,5,7), with 7 designated as the Euler-subtree root, and put

$$
M=
\begin{pmatrix}
1&0&5\\
0&1&1\\
3&1&0
\end{pmatrix}.
\tag{8}
$$

The row sums are ((6,2,4)). The diagonal deficits are (d=(5,1,4)), and the off-diagonal column products are

$$
C_{\rm off}=(7^3,7,3^5\cdot5)=(343,7,1215).
$$

They satisfy the exact global balance

$$
\prod C_{\rm off}=3^5\cdot5\cdot7^4,
$$

the non-Euler polarity inequalities

$$
3^5<343<2\cdot3^5,\qquad5<7<2\cdot5,
$$

and the Euler-root inequality

$$
1215<7^4<2\cdot1215.
$$

The directed support is strongly connected. For each nonempty (U\subseteq\{3,5\}), the exact incoming and outgoing products are respectively

$$
(3^5,7^3),\qquad(5,7),\qquad(3^5\cdot5,7^4).
$$

Every pair is coprime and obeys

$$
\operatorname{In}(U)+2\le\operatorname{Out}(U)<2\operatorname{In}(U).
$$

None of the three incoming products is a square. The obstruction follows alternative 2 with elimination order (3,5).

Thus exact conservation, parity, strong connectivity, strict polarity and every factor-two cut squeeze still permit the no-square-cut branch. Any proof that closes this branch must use arithmetic information absent from (8), such as multiplicative orders, cyclotomic factorization, or the requirement that every entry actually arise from divisor sums. Further recursion on the abstract cut axioms simply reaches this three-root obstruction.

## 4. Checks and next obligation

Run `python3 -B verify_two_boundary_20261221_TB4.py` with Python 3.9+ and assertions enabled. It checks every equality and inequality in the three-root countermodel, the parity elimination, and 67 mutually linked prime pairs below 300 with even exponent through 20 and Euler exponent through 17. Those finite pairs illustrate the two-boundary algebra and reciprocal bound. They do not instantiate an odd perfect number.

The parity argument uses the displayed matrix hypotheses. It has no Lean verification here.

The next proof target is now narrower. Exclude the three-root parity-hub pattern, or show that any arithmetic realization forces a square incoming cut before the recursion reaches it. The two-boundary identity in Section 1 says that deleting the smallest regular component and the Euler component leaves only two external numerator labels, so this target is independent of the number of internal components.
