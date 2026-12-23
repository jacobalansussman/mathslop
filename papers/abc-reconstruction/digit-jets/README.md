# When do digits force derivatives?

**Polynomial models, an all-primes index and the jets of a shear**  
MathSlop · 23 December 2026 · AI-assisted research draft for review

[21-page paper](Digit-jets.pdf) · [TeX](source/Digit-jets.tex) · [All checks](source/)

**Knowing the arithmetic of every ordinary residue leaves a choice in how that arithmetic extends to infinitesimal changes.** In the class studied here, we classify the choices. One global compatibility condition on degree forces the usual Witt tower and its polynomial arithmetic derivative. A separate tensor experiment detects the same distinction.

**Follow-up** · [What the height can see](../height-tests/) realizes the index in the finite adelic height, proves sharp thresholds for partial rank and recovers every bounded profile from two asymptotic coefficients of the symmetric ranks.

## The smallest example

Take two binary digits. The two candidate second coordinates for addition are

$$
 b+d+ac \qquad\text{and}\qquad b+d+a^2c^2 .
$$

They agree on bits. They extend to full towers whose rings on every perfect field are naturally isomorphic. Over the ring where $t^3=0$ and $t^2\ne0$, doubling $(t,0)$ gives $(0,t^2)$ in one and zero in the other. Any amount of extra precision on the ordinary integer points misses this distinction.

## What the draft proves

For each prime, assume a tower of commutative unital polynomial rings in the sense of ring schemes, with one affine coordinate per digit. Truncation forgets the last coordinate. The residue line has ordinary arithmetic and the prime-field points at depth $n$ have characteristic $p^n$.

* **Theorems 1 and 2** classify the towers by nondecreasing extra Frobenius exponents $0=d_{p,0}\le d_{p,1}\le\cdots$. Only the ordinary tower admits the canonical perfect-field operation $\delta(x)=(F(x)-x^p)/p$ as a polynomial map from each precision to the preceding one. On the integers the Fermat quotient $(a-a^p)/p$ is already determined.
* **Theorem 4** charges one common integer-valued polynomial against the scaling degree at every prime. If $H_D$ is the base-two logarithm of the resulting lattice index in degree at most $D$, then

$$
\lim_{D\to\infty}\frac{H_D}{D+1}
=\sum_p (1-p^{-d_{p,\infty}})\log_2 p .
$$

Here $d_{p,\infty}=\sup_i d_{p,i}$. The limiting loss is zero for the ordinary towers and at least half a bit per coefficient for any other family. The bound is sharp. **This cost is an additional test proposed in the paper.**

* **Theorem 5 and Section 16** recover the exponents using the joint rank of centered degree cuts on repeated tensor powers. Marginal Gaussian limits alone lose the information.
* **Lemma 6 and Theorem 7** recover the full algebra of local coefficient tests from the homogeneous pieces of the unit shear $(X,V)\mapsto (X+V,V)$. In the ordinary model repeated $p$-th powers of the first infinitesimal operator reach each digit. An extra Frobenius exponent breaks that chain. Higher coefficients still recover all the jets.
* **Theorems 8 and 9** show how tensor powers amplify a missing degree. Even the permutation-invariant ranks determine every weight by inversion of a partition generating function.

## Relation to the abc project

The [earlier finite model](../action-geometry/) studied a particular arrangement of majority subspaces. This paper changes the question to the digit arithmetic itself. It does not assume the dimension bound in that paper.

The [Witt vanishing overview in the readable Lean proof](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Main.lean) motivates the variable shear and the role of coordinate weights. Section 19 distinguishes the formal jet calculation from the quantitative height and near-containment estimates of that proof. The paper does not derive the new index bound from those estimates, identify an unpublished definition of absolute shtukas or supply another proof of abc.

## Reproduce

Run from this directory with Python 3.10 or newer and SymPy 1.14.0. Only the last program uses SymPy. All assertions should be enabled.

~~~sh
set -e
for t in information tensors jets
do
  python3 -B "source/$t.py" > "/tmp/mathslop-digit-$t.json"
  diff -u "source/$t.json" "/tmp/mathslop-digit-$t.json"
done
~~~

| Source | What it checks | Output |
| --- | --- | --- |
| [information.py](source/information.py) | Forward differences, the index 108 at two primes, delayed exponents and centered tensor ranks | [JSON](source/information.json) |
| [tensors.py](source/tensors.py) | Ordered and symmetric ranks, small brute-force comparisons, and inverse recovery of costs through degree 512 | [JSON](source/tensors.json) |
| [jets.py](source/jets.py) | Ghost polynomials, ring operations, infinitesimal tests, symbolic shears and triangular coefficient operators | [JSON](source/jets.json) |

The computations verify specific instances. The mathematical proofs have not been formalized or independently reviewed. No priority claim is made.

The PDF was built with Tectonic, URW Base 35 at the path in the preamble, DejaVu Sans Mono and Computer Modern. With a populated TeX cache on Debian use the following command.

~~~sh
tectonic --only-cached -Z search-path=/usr/share/texlive/texmf-dist/fonts/type1/public/amsfonts/cm -Z search-path=/usr/share/texlive/texmf-dist/fonts/type1/public/amsfonts/cmextra --outdir . source/Digit-jets.tex
~~~

[ABC reconstruction](../) · [MathSlop](../../../)
