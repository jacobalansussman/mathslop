# Prime multiplicities in the diagonal shtuka boxes

Jacob Sussman · AI-assisted proof draft for review · 30 December 2026

## 1. The score as a discrepancy

Let $Y>1$ be an odd square, $T=\sigma(Y)$ and $T/Y=A/D$ in lowest terms, with $1<A/D<2$. Set $H=\log Y$, $b=\log(A/D)$, $J=\log D$ and $K=\log A$. The [stationary concentration test](https://github.com/jacobalansussman/mathslop/blob/f25d7ba510e1c28393ebfa89872e44666f4b6ae9/papers/odd-perfect-numbers/19-Feedback/Feedback.md) asks about the score $R(Y)=JK/(bH)$ when $\gcd(A,Y)=1$. Our calculations also allow surplus copies at primes of $Y$.

Label a copy by $\alpha=(q,j)$ with $q\mid YT$ prime and $1\le j\le\max(v_q(Y),v_q(T))$. Let $u_Z$ have coordinate $\sqrt{\log q}$ if $j\le v_q(Z)$, zero otherwise. In particular the coordinates for $Y,T$ start at the same end. Then
$$
 \begin{aligned}
 \|u_Y\|^2&=H,\qquad \|u_T\|^2=H+b,\qquad
 \langle u_Y,u_T\rangle=\log\gcd(Y,T),\\
 L&=\|u_Y-u_T\|^2=J+K,\qquad
 R(Y)=\frac{L^2-b^2}{4bH}.
 \end{aligned}\tag{1}
$$
There are $O(H)$ labels. The challenge is to retain multiplicity in a construction using algebras of bounded rank.

We show that a family of quadratic characters with auxiliary integer labels realizes the entire Euclidean geometry above to arbitrary inverse-power accuracy via coefficients of **diagonal boxes**. Each algebra has rank two. The number of boxes grows. We also prove a sharp obstruction for a different approach using one Kummer representation. Neither result asserts $R>1$ in general.

## 2. Obtaining the Gram matrix from the definitions

Use the definitions in [constantterm/gln at 9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451), interpreted mathematically. We assume the stated heighted place system axioms where boxes are mentioned. We have not built the external Lean development or assumed its Langlands conclusion. The underlying estimates on finite sums need no such system.

Attach to every label $\alpha=(q,j)$ an integer $c_\alpha>0$ coprime to $YT$. At an odd prime $r\nmid YT\prod c_\alpha$ use
$$
 x_\alpha(r)=\left(\frac{q c_\alpha}{r}\right).
$$
For every distinct pair $\alpha,\beta$ use the quadratic character $\eta$ of the product of their radicands. We choose the integers below so that every pair has nonsquare product. With $G=\{1,-1\}$ take
$$
 O=\mathbb Z_2[G],\quad \rho(g)=\chi_2(g)[\eta(g)],\qquad
 \operatorname{tr}(z)=2z_1,
$$
where $\chi_2$ is cyclotomic, brackets denote group basis elements and $z_1$ is the identity coefficient. Take the full absolute Galois group of $\mathbb Q$ and the same excluded set $S$ for all pairs, consisting of $0,2,3$ and all primes dividing $YT\prod c_\alpha$.

These data meet [GalRep and Shtuka.Small](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28225-L28300) along any sequence with $H\to\infty$, any choice of one pair per index and $\log c_\alpha=O(H)$ uniformly. In the [index definition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L27732-L27760) take $U=H$ and a nonprincipal ultrafilter.

* The characters are continuous and unramified outside $S$, whose log sum is $O(H^2)$. The trace pairing has matrix $2I_2$, of nonzero determinant. Good Frobenius traces are $2r$ or zero.
* One lift per sign gives a spanning frame at depth zero. Conversely any frame of size two spanning modulo two must contain both signs. As $\chi_2$ is odd, the union of its indicated congruence classes is the entire Galois group.


At depth $n\ge1$ put $X=\exp((\log n)^2)$. Take the primes $r\notin S$ in $[X,e^{1/2}X]$, weighted proportionally to $(\log r)/r$, and suppose the window is nonempty. Write $\mathbb E_r$ for this average. At $(n,n)$ and any positive scale the box for the pair has chart coefficients
$$
       (-2w_+,-2w_-),\qquad
       w_\pm=\Pr_r\{x_\alpha(r)x_\beta(r)=\pm1\}.
$$
Here we use the coefficient formula in [Quadratic, Section 4](https://github.com/jacobalansussman/mathslop/blob/e55a0a553cd84d69ce5c62dfdf3b16a6cbdda206/papers/odd-perfect-numbers/05-Harmonic/Quadratic.md). Indeed the [base box and split inclusion](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28068-L28087) at $t=n$ give equality on the selected group axis with coefficient $-1$ and on the other axis with coefficient zero. A unit and any choice of splitting preserve the relations at every cut of these coefficients, by [chart congruence](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L27889-L27908). The [chart integration axiom](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28017-L28029) then averages over places. Their [measure](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L27618-L27655) gives equal total mass per prime before weighting, and the factor two is the rank in the spread formula.

Thus the displayed charts supply the matrix
$$
       M_{\alpha\beta}=\mathbb E_r x_\alpha(r)x_\beta(r)=w_+-w_-,
                  \qquad M_{\alpha\alpha}=1 .
$$
This uses the labelled coefficients, beyond their squared norm alone. For any real vector $z$ we obtain
$$
                     E(z)=\mathbb E_r\Big(\sum_\alpha z_\alpha x_\alpha(r)\Big)^2
                          =z^\top M z .
$$

## 3. Uniform accuracy without a zero hypothesis

**Theorem 1.** With $n=\lceil H\rceil$, one can choose the $c_\alpha$ so that for every fixed $B>0$, uniformly for all sufficiently large $H$,
$$
             \left|E(z)-\|z\|^2\right|\le H^{-B}\|z\|^2
                        \qquad\text{for every }z.                   \tag{2}
$$
One choice works simultaneously for all fixed powers in this asymptotic sense. In particular all supports, groups of rows and coefficient vectors can be selected after choosing the labels.

**Proof.** Initially omit only primes dividing $6YT$. In this preliminary window let $\lambda_r$ be the normalized weights. By the [prime number theorem](https://kskedlaya.org/ant/chap-pnt.html) and partial summation the total unnormalized weight tends to $1/2$, since omitting those primes costs $O(H/X)$. Thus $\max\lambda_r=O(\log X/X)$.

Let $P=\operatorname{rad}(6YT)$ and take $c_\alpha=1+P u_\alpha$ with the $u_\alpha$ independent uniform integers from 1 through $\lceil X^4\rceil$. Their log sizes are $O(H)$ since $\log X=o(H)$. Temporarily use the quadratic symbol zero at divisors of the labels. For distinct preliminary primes $r,s$,
$$
              |\mathbb E_{u_\alpha}x_\alpha(r)x_\alpha(s)|
                        \le rs/\lceil X^4\rceil=O(X^{-2}).
$$
Complete blocks modulo $rs$ have mean zero by the Chinese remainder theorem. For distinct labels the preliminary mean $Z_{\alpha\beta}=\sum_r\lambda_r x_\alpha(r)x_\beta(r)$ consequently satisfies
$$
     \mathbb E_u Z_{\alpha\beta}^2
           \le\sum_r\lambda_r^2+O(X^{-4})=O((\log X)/X).
$$
This uses independence of the two label choices for $r\ne s$. A union bound and the second moment inequality give $\max_{\alpha\ne\beta}|Z_{\alpha\beta}|\le X^{-1/4}$ with probability $1-O(H^2\log X/\sqrt X)$. Fix any success. Removing all primes dividing any $c_\alpha$ costs $O(H^2/X)$ in weight by the bound on their combined log size. After renormalization all off-diagonal entries are $O(X^{-1/4})$, and the diagonal is exactly one. In particular a square product for any two labels would give an impossible entry of one. The absolute off-diagonal row sums are $O(H X^{-1/4})$, smaller than any inverse power of $H$. This proves (2). $\square$


**A finite test.** For any successful construction, let $\varepsilon=\max_\alpha\sum_{\beta\ne\alpha}|M_{\alpha\beta}|$. Even for a finite window, if a collection of observed labels $F$ satisfies
$$
        E\big((u_Y-u_T)|_F\big)>(1+\varepsilon)\sqrt{b^2+4bH},
                                                                    \tag{3}
$$
then $R(Y)>1$. Restriction sets all other coefficients to zero. Indeed the quadratic form is at most $1+\varepsilon$ times the squared norm of this projection, which is bounded by $L$. Equivalently, the full quadratic form in (1) gives $L$ to relative error at most $\varepsilon$. Since $D\ge3$ and $b<\log 2$, the relative error in $R$ is at most $2(2\varepsilon+\varepsilon^2)$ after substituting this estimate for $L$ and retaining exact $b,H$. This is a representation of the test. When both factorizations are known, a gcd is simpler.

In particular the construction can use labels tracking prime targets that survive a height estimate. As one example, let $S_p=\sigma(p^{a_p})$ for $p^{a_p}\parallel Y$. Define
$$
 C=\sum_{q\mid T}\left(\#\{p:q\mid S_p\}-1\right)\log q,
 \qquad W=\log\operatorname{rad}Y .
$$
Here $C$ counts sharing between distinct sources, ignoring repetitions within any one source. Then
$$
 K\ge \log\operatorname{rad}T-W
      =\sum_p\log\operatorname{rad}S_p-C-W .                         \tag{4}
$$
Indeed every prime of $T$ absent from $Y$ divides $A$. These primes give a projection onto the first copies carrying surplus. Under ordinary integer $abc$, apply the inequality with fixed $\xi>0$ to $1+(p-1)S_p=p^{a_p+1}$. This gives
$$
    \log\operatorname{rad}S_p
      \ge (a_p+1)(1-\xi)\log p-2\log p-O_\xi(1).
$$
Since $\omega(Y)=o(H)$ by the factorial lower bound, summing and letting $\xi$ tend to zero gives $K\ge H-2W-C-o(H)$. Hence bounded $R$ forces
$$
              C\ge\sum_{p\mid Y}(a_p-2)\log p-o(H).                 \tag{5}
$$
This conditional restriction needs no chart axiom. It identifies a loss of information in the first-copy projection. In particular, if $C=o(H)$, all but $o(H)$ of the log size must be in components of exponent two. A power $a_p\ge4$ contributes at least half its log size to the right of (5). For the precise integer $abc$ input see [Descent, Section 1](https://github.com/jacobalansussman/mathslop/blob/e55a0a553cd84d69ce5c62dfdf3b16a6cbdda206/papers/odd-perfect-numbers/05-Harmonic/Descent.md) for the weaker exponent-two instance and [MovingPlaces, Section 5](https://github.com/jacobalansussman/mathslop/blob/e55a0a553cd84d69ce5c62dfdf3b16a6cbdda206/papers/odd-perfect-numbers/05-Harmonic/MovingPlaces.md) for the ordinary family. We require the latter for arbitrary $\xi$.

## 4. Why one fixed Kummer algebra has limited resolution

A different idea is to encode a multiplicity $m$ by raising one translation to its $m$th power. This is the natural operation on a compatible tower of $2$-power roots, since taking the $m$th power multiplies its Kummer exponent by $m$. There is a rank obstruction already in the smallness requirements.

**Theorem 2.** Let $O$ be a finite free nonzero $\mathbb Z_2$-algebra of rank $d$ with a cyclic trace pairing nondegenerate in the sense of [IsTrace](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28226-L28229). Let $\rho$ be a continuous representation of an open subgroup $G$ of the absolute Galois group of $\mathbb Q$, of index at most $B$, into $O^\times$. Suppose $\rho(G)$ spans $O$ over $\mathbb Q_2$ after tensoring, as required by any finite-depth frame. Suppose a procyclic pro-2 translation with image $u$ satisfies
$$
                  \rho(g)u\rho(g)^{-1}=u^{\chi_2(g)}\quad(g\in G).
$$
Here $u$ topologically generates the procyclic image. Then $u$ has finite order, and if its order is $2^e>1$ then
$$
                          B d\ge 4^{e-1}.                           \tag{6}
$$
This relation holds for the translations in the image of the usual Kummer quotient adjoining the $2$-power roots of unity and compatible $2$-power roots of positive rational numbers. Indeed translations fix the roots of unity and multiply the chosen roots by roots of unity. Conjugation acts on these multipliers through $\chi_2$. For a subgroup take only translations in that subgroup's quotient image.


**Proof.** Some $v=u^{2^a}$ lies in $1+4O$ by finiteness modulo four and the pro-2 assumption. In the complete algebra take $Z=\log v$ by the convergent power series. Then $\log v^z=zZ$ for $z\in\mathbb Z_2$ by continuity from the ordinary nonnegative integers. The power-series identity for integral powers takes place in the commutative subalgebra generated by $v$. Also if $v\ne1$ and $v-1$ is divisible exactly by $2^l$ with $l\ge2$, all terms after the linear one are divisible by $2^{l+1}$, giving $Z\ne0$.

Conjugation thus sends $Z$ to $\chi_2(g)Z$. By cyclicity the pairing with $\rho(g)$ satisfies
$$
                 \operatorname{tr}(\rho(g)Z)
                    =\chi_2(g)\operatorname{tr}(\rho(g)Z).
$$
Since $\chi_2(G)$ is open in $\mathbb Z_2^\times$, the elements with $\chi_2(g)\ne1$ are dense in $G$. The pairing vanishes there and hence everywhere, so the frame and nondegeneracy imply $Z=0$. Thus $v=1$.

Now extend scalars to an algebraic closure of $\mathbb Q_2$. Left multiplication by $u$ has finite order $2^e$ and is diagonalizable. At least one eigenvalue has order $2^e$. The polynomial $X^{2^{e-1}}+1$ is irreducible over $\mathbb Q_2$ by Eisenstein after shifting by one, so all $\varphi=2^{e-1}$ primitive eigenvalues occur. Their spectral idempotents $P_\lambda$, polynomials in $u$, are nonzero orthogonal elements of the extended algebra. The image of $\chi_2(G)$ modulo $2^e$ has index at most $B$ in the units by [cyclotomic surjectivity](https://math.stanford.edu/~conrad/121Page/handouts/cyclotomic.pdf). In each of its orbits of primitive roots, for every ordered pair $\lambda,\mu$ there is a $g$ with $\rho(g)P_\lambda\rho(g)^{-1}=P_\mu$. Thus $P_\mu\rho(g)P_\lambda\ne0$. Distinct ordered pairs give independent elements, by multiplying on both sides by the idempotents. There are at least $\varphi^2/B$ pairs, proving (6). $\square$

**Sharpness for full $G$.** Fix an odd prime $q$ and $m=2^e$. The extension $\mathbb Q(\zeta_m,q^{1/m})$ has Galois group $(\mathbb Z/m)\rtimes(\mathbb Z/m)^\times$. Indeed the [cyclotomic field is unramified at $q$](https://math.stanford.edu/~conrad/154Page/handouts/undergraduate-number-theory.pdf#page=111), so $X^m-q$ is Eisenstein there. The full set of affine actions on roots is obtained by degree. On the lattice $\mathbb Z_2[\zeta_m]$ let a translation act by multiplication by $\zeta_m$ and a unit $b$ by $\zeta_m\mapsto\zeta_m^b$. The endomorphism algebra has rank $\varphi^2$. Its matrix trace works. The idempotent argument above, which once the order is finite uses no frame hypothesis, gives the entire algebra over the fraction field. A finite-depth frame follows by selecting a basis from the images and clearing denominators. For fixed $m,q$ the constant family meets the other smallness bounds, since only finitely many primes ramify and the matrices in the power basis are signed permutations.

In particular a single translation distinguishing $m'=0,\ldots,M$ via the powers $u^{m'}$ requires $Bd>M^2/4$ for $M\ge1$. This limits a specific method for encoding local orders. It says nothing against an arbitrary non-Kummer representation, a varying-rank construction or precomputing one character for each binary digit.

## 5. Scope and checks

The multiplication test of Section 4 and the many separately labelled boxes of Sections 2–3 use different inputs. The latter preserve even multiplicities by inserting an additional label for each copy. They supply a common near-isometry **for any pair of odd integers of comparable log size**, so near-isometry alone cannot enforce a lower bound on their discrepancy. For example take $Y=9t^2$ with $t$ odd and coprime to 11. At $T=11t^2$ the ratio $A/D=11/9$ is fixed, so $R$ computed from this ratio tends to zero. At $T=Y+2$ the discrepancy is $2H+o(1)$ and the ratio score tends to infinity. These comparisons concern general integers and do not impose $T=\sigma(Y)$.

The [checker](check.py) evaluates labelled quadratic signs on finite prime windows, tests a finite discrepancy inequality, verifies the overlap identity and checks dimensions of affine actions. No use of the full Langlands theorem, the closed quotient hypothesis or an equality of boxes off the diagonal is claimed. These calculations do not establish the desired lower bound for arbitrary odd squares.


### Testing the outputs of the adaptive search

With the accompanying [leaf table](../learning/leaves.csv) present, the checker independently factors each $Y$, recomputes its divisor sum and takes **every** copy label into the degree-two character comparisons at $n=26$. All 38 leaves pass (3) by integer interval arithmetic. This checks the threshold on the supplied list independently of the score formula used to rank the leaves. It does not certify completeness of that list. The two additional comparisons at $Y=3^{32}$ use synthetic $T$ and the numerical checks at $n=31$ are illustrative.

For reproducibility the integer comparisons bound natural logs at scale $Q=2^{64}$. After removing powers of two, for $1\le x\le2$ the first 24 terms of $2\operatorname{arctanh}((x-1)/(x+1))$ rounded down individually cost at most 24 scaled units. The scaled tail is at most $2Q\,3^{-49}/(49(1-1/9))<1$. Integer square roots supply bounds on the coefficients. Log comparisons bracket the window endpoints, even if their initial estimates used floating point. We lower bound the weighted squared sum by interval evaluation before dividing by the upper total weight. For the correlation error, each signed unnormalized entry computed with lower weights has absolute error at most the total weight interval width. The checker uses the resulting upper row sums divided by the lower total weight in (3).

