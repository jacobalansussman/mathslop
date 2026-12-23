# Pascal interpolation and Witt digits

**When does an integral basis survive a change of coordinates?**  
MathSlop · 23 December 2026 · AI-assisted research draft for review

[Paper](Pascal.pdf) · [Lean source guide](Sources.md) · [TeX](source/Pascal.tex) · [Exact checks](source/)

The division step in the [public Lean rewrite](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Interpolant/Fractions.lean#L34-L51) supplies a full integral basis when we vary the interpolation order. Reading that basis from the digits is a separate problem. We identify a repetition law that solves it in the [polynomial digit models](../digit-jets/) and give a counterexample for the weaker shift law.

**Follow-up** · [One block recovers the Witt digits](../translations/) obtains the repetition test from the explicit product on the full carrier at a suitable shift of the weight origin. It also identifies the limitations of using order estimates alone.

## The calculation

The inverse of $(1-Y)^n$ through degree $D$ has coefficients $\binom{n+j-1}{j}$ for $0\le j\le D$. As functions of the order $n$ they have determinant one in the lattice of integer-valued polynomials. A complementary identity allows the denominator exponent to vary while the jet order stays fixed.

One can also use the output of the elementary division step itself. With initial polynomial one and denominator $q$, it gives

$$
f_{q,n}(X)=\frac{1-(1-qX)^n}{q}.
$$

Its $j$th coefficient is $(-q)^{j-1}\binom nj$ for $j\ge1$. Using $q=2,3$ and Bézout recovers $\binom nj$ integrally. This concerns the full output polynomials. Their jets of order below $n$ at the interpolation centres are constant.

## What forces ordinary arithmetic?

Fix a prime $p$. An extra Frobenius exponent $d_i$ replaces the ordinary digit coordinate $X_i$ by $X_i^{p^{d_i}}$. Let $H(y,T)$ lift the inverse series to a polynomial function of a digit input $y$, with $H(0,T)=1$ and first coefficient $y_0$.

| Test | Conclusion |
| --- | --- |
| Add one input, $H(y+1,T)=H(y,T)/(1-T)$ | Every delay profile passes at every depth. |
| Also combine $p$ identical variable inputs, $H(py,T)=H(y,T)^p$ | Through degree $p^i$, precisely the profiles with no delay through digit $i$ pass. |
| Allow first coefficient $y_0^{p^s}$ | The minimum $s$ that passes through degree $p^i$ is exactly $d_i$. |

For the first delayed binary digit, adding one sends $(x,y)$ to $(x+1,y+x^2)$. The series starts with $1+xT+(y+x^3)T^2$ and obeys the shift rule. Doubling at degree two would require $x^4=x^2$. Tests on bits alone cannot distinguish the two expressions.

## Symmetric lifts and the cost across primes

Keeping the inverse factors as separate variables gives the classical ring of symmetric functions. Invariance under inserting complete cycles of roots of unity of prime orders different from $p$ selects the ordinary p-typical Witt coordinates. Treating **all** these invariant polynomials as observables is an extra choice.

Section 11 gives a local projection preserving the integer tests. Theorem 7 shows that one integral symmetric representative works at every prime under those projections exactly when the value test passes the [previous paper’s degree constraints](../height-tests/). Its determinant cost is therefore known. Demanding literal invariance of an unchanged formula at every prime instead leaves only ordinary integer-coefficient polynomials on the diagonal.

## A test that tolerates errors

Theorems 8–10 give finite-dimensional comparisons over rational function fields. A missing Frobenius root cannot be represented by matrices on more than a controlled fraction of directions. For a truncated shift of length at least $2p^i$, weighted normalized rank error strictly below one quarter excludes any delay at digit $i$ under Section 15's hypotheses.

There is also a test directly on subspaces. For a rational family $G(t)$ and a subspace $U$ defined over $k(t^p)$, the rank of the derivative of $G$ into the quotient by $G$ is at most $\dim G+\dim U-2\dim(G\cap U)$. This comparison is independent of a choice of operators presenting $U$.

**The open step** is to obtain the variable repetition law or a sufficiently accurate realization from the actual digit filtrations. The published estimates on order do not come with the normalized rank comparisons used here. These results do not establish the contents of a private theory or give a proof of abc.

## Reproduce

From this directory, use Python 3.10 or newer with assertions enabled. No third-party packages are required.

~~~sh
set -e
for t in division descent symmetry operators
do
  python3 -B "source/$t.py" > "/tmp/mathslop-pascal-$t.json"
  diff -u "source/$t.json" "/tmp/mathslop-pascal-$t.json"
done
~~~

| Program | Scope | Output |
| --- | --- | --- |
| [division.py](source/division.py) | Both truncated inverses, division, Taylor conditions, coefficient bounds and basis determinants | [JSON](source/division.json) |
| [descent.py](source/descent.py) | 135 systems over finite fields and simultaneous degree-five lifts via the Chinese remainder theorem | [JSON](source/descent.json) |
| [symmetry.py](source/symmetry.py) | Cycle invariants, polynomial replication, and a symbolic shift counterexample | [JSON](source/symmetry.json) |
| [operators.py](source/operators.py) | Matrix pencils, finite samples, truncated shifts and subspace distances | [JSON](source/operators.json) |

The PDF uses Tectonic, URW Base 35 at the path in the preamble, DejaVu Sans Mono and a populated TeX cache.

~~~sh
tectonic --only-cached -Z search-path=/usr/share/texlive/texmf-dist/fonts/type1/public/amsfonts/cm -Z search-path=/usr/share/texlive/texmf-dist/fonts/type1/public/amsfonts/cmextra --outdir . source/Pascal.tex
~~~

The computations verify finite instances. The paper has not been independently reviewed or formalized in Lean. No priority claim is made.

[ABC reconstruction](../) · [MathSlop](../../../)
