# One block recovers the Witt digits

**Reading arithmetic from changes of grading**  
MathSlop · 23 December 2026 · AI-assisted research draft for review

[Paper](Transitions.pdf) · [Pinned Lean source guide](Sources.md) · [TeX](source/Transitions.tex) · [Exact checks](source/)

The [previous paper](../pascal/) asked whether the public translation operators can supply a repeated-input test that detects hidden Frobenius powers. **For the explicit product of digit translations, observing the full operator at a suitable shift of the weight origin is enough.** Integer translates of a single scalar entry recover all the ordinary Witt coordinates by polynomial formulas.

The input is the [explicit construction in Sernau’s Lean rewrite](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/WittAction/Translation.lean#L202-L242) with the [digit filtrations](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/WittAction/DigitExtension.lean#L151-L167). We use a full-depth block at an admissible prime and depth, assume positive one-digit norm, and allow the real weight shifts provided by the construction. A single rational shift then suffices. The argument uses polynomial dependence on variable inputs over the algebraic closure.

## How to recover the digits

The gradings at the last two centers differ. At some cut the difference of their projections is visible in the first level above that cut. On that level, composition of transitions becomes addition. For $n=j+1$ digits, a fixed scalar observation after subtracting a constant and normalizing has the form

$$
f(X)=X_j+\sum_{i<j}a_i X_i^{p^{j-i}}.
$$

For each $l<j$, Witt carries give the identity

$$
X_l=\sum_{r=0}^{p^{j-l}-1}\big(f(X+rp^l)-f(rp^l)\big).
$$

The integer values $f(p^i)$ give $a_i$. Subtract the known terms to get $X_j$. For two binary digits the observation is $f(x,y)=y+a x^2$. Adding one sends $(x,y)$ to $(x+1,y+x)$, so the difference is $x+a$. Removing the constant recovers $x$, then $y$ follows.

## What this forces

| Observation | Consequence |
| --- | --- |
| One such scalar and its integer translates | They generate the whole polynomial coordinate ring. This excludes every nonzero delay through the tested depth in the [digit models](../digit-jets/). |
| The normalized series made by taking finite differences of the recovered last digit | Through degree $p^j$ it satisfies $H(X+1,T)=H(X,T)/(1-T)$ and $H(pX,T)=H(X,T)^p$. For this particular series the addition law with two independent inputs can fail at degree six. |
| A polynomial approximation using $X_j^q$ in place of $X_j$, with $q$ a positive power of $p$ greater than one | If the detected block has normalized rank $b$, the full rank error is at least $(1-1/q)b-\epsilon$ outside a finite set on each last-digit line, for every $\epsilon>0$. Section 10 gives the finite sample inequality. |
| Only the induced action on a bounded window of weights | A two-dimensional flag example loses the derivative on every such window. It tests the flag axioms alone. |

**What remains open.** The public estimates control distribution order. The argument does not give a uniform lower bound for $b$, establish detection for every witness satisfying those estimates, or show that the restricted observations used downstream retain the separating block. The public parameterization already uses ordinary Witt coordinates. We prove how to recover them from specified observations of that realization. We make no claim to have identified any private theory or proved abc.

## Reproduce

Use Python 3.10 or newer with assertions enabled. The polynomial calculation uses SymPy, tested with version 1.14.0. The other programs use only the standard library.

~~~sh
set -e
for t in digits levels ranks
do
  python3 -B "source/$t.py" > "/tmp/mathslop-translations-$t.json"
  diff -u "source/$t.json" "/tmp/mathslop-translations-$t.json"
done
~~~

| Program | Exact checks | Output |
| --- | --- | --- |
| [digits.py](source/digits.py) | 14 prime and depth pairs, Witt carries, recovery, both series identities, two explicit defects of the stronger addition law | [digits.json](source/digits.json) |
| [levels.py](source/levels.py) | 480 cuts on 48 flag tuples, 2,040 products, a moving-center counterexample and loss at a boundary | [levels.json](source/levels.json) |
| [ranks.py](source/ranks.py) | 216 finite sample inequalities and 84 companion ranks over finite extensions | [ranks.json](source/ranks.json) |

The small-prime experiments test algebraic identities. The large-prime conditions of the upstream application are separate. No Lean verification or independent review of the new arguments is claimed.

The PDF uses Tectonic with a populated cache, URW Base 35 fonts at the path in the preamble and DejaVu Sans Mono.

~~~sh
tectonic --only-cached -Z search-path=/usr/share/texlive/texmf-dist/fonts/type1/public/amsfonts/cm -Z search-path=/usr/share/texlive/texmf-dist/fonts/type1/public/amsfonts/cmextra --outdir . source/Transitions.tex
~~~

[ABC reconstruction](../) · [MathSlop](../../../)
