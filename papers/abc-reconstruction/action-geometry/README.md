# How much symmetry must act?

**Dimension bounds and a uniform gap for the tensor majority problem**  
MathSlop · 23 December 2026 · AI-assisted mathematical draft for review

[26-page paper](Actions.pdf) · [TeX](source/Actions.tex) · [Dimension certificate](source/rigidity.py) · [Results](source/rigidity.json) · [All programs](source/)

**[Follow-up on arithmetic differentiation](../digit-jets/)** — The next paper studies the polynomial arithmetic of digits directly. It classifies the ambiguity left by ordinary residues and gives an all-primes degree test and tensor rank criteria for recovering Witt differentiation.

## The reconstruction in a bounded range

Take the $n$-site family of half-dimensional spaces labeled by three letters per site. Prescribe the normalized pair intersection dimensions of ordinary tensor majority. Require a rational linear action realizing all independent letter permutations and all permutations of the sites.

**Theorem 10** in Sections 17–24 gives the strongest result. At $n=53{,}567$, put $D=2^n$. If the ambient dimension satisfies $N\le 10{,}000D$, the entire labeled arrangement is forced to be ordinary tensor majority up to copies. The bound concerns the arrangement of subspaces. It does not identify the action on the space of copies.

The [24-test arithmetic obstruction](../integral-symmetry/) therefore rules out every common full lattice in this dimension range. The divisibility in Section 3 raises the necessary dimension for an exact symmetric arithmetic solution to

$$
N \ge \left(10{,}000+\frac{1}{512}\right)2^{53{,}567}.
$$

The cutoff is a sufficient range for the proof. **Existence in larger dimension remains open.** This is a result about a finite model used in the [abc reconstruction project](../). It does not establish the full global arithmetic reconstruction or identify an unpublished theory.

## Why the third letter matters

Two letters at each site give a binary cube. The opposite projections commute, so each simultaneous eigenspace carries a sign rule. A rule is periodic if some nonidentity translation leaves all its values unchanged.

1. The dimension bound makes every nonperiodic rule symmetric after choosing a center. The third letter forces a second rule to agree with it on a specified half of the cube. This determines the parity of all changes in the symmetric profile.
2. Changing the binary frame preserves the sum of periodic eigenspaces. This lets the ternary cycles act on that subspace even though its definition used binary choices.
3. A ternary character with full support there would supply every binary character. Around the middle levels, the dimension cap forces too many of those characters to come from signed parity rules. The exact pair ranks give too little Fourier mass for that to happen.
4. The highest Fourier coefficient then forces every rule to be translated majority. The [fourfold intersection criterion](../pair-geometry/) identifies the entire rational arrangement.

## What survives without a dimension cap

Theorem 8 gives a separate result at the same length. In any finite fully symmetric solution of the pair and arithmetic constraints, the fraction of one oriented checkerboard on each binary square must satisfy

$$
\gamma>2^{-2^{160727}}.
$$

The number is far too small to guide a numerical search. It excludes a sequence of exact solutions with this fraction tending to zero. The proof extracts actual ordinary tensor copies from a small error in the square statistic, then compares lattice indices after truncating elementary divisors at several depths. It allows lattices mixing the copies and the remaining directions.

Sections 1–7 give a minimum dimension for every odd length at least three, a separate obstruction to adding directions fixed by all site cycles, and a reduction of unrestricted existence to one rational projection on a sum of regular representations.

## Reproduce

Run from this directory with Python 3.10+ and SymPy 1.14.0. Only the last two programs in the loop need SymPy. The tests were run with Python 3.12 and assertions enabled.

~~~sh
set -e
for t in rigidity checks sectors lattices
do
  python3 "source/$t.py" > "/tmp/mathslop-actions-$t.json"
  diff -u "source/$t.json" "/tmp/mathslop-actions-$t.json"
done
python3 ../integral-symmetry/source/certificate.py > /tmp/mathslop-actions-prior.json
diff -u ../integral-symmetry/source/certificate.json /tmp/mathslop-actions-prior.json
~~~

| Program | Scope |
| --- | --- |
| [rigidity.py](source/rigidity.py) | Integer bounds for the 500 central levels, Fourier formula through 25 sites, profiles through 23 at lengths congruent to 3 modulo 4, and the endpoint exception in the layer argument |
| [checks.py](source/checks.py) | All odd sign rules at three and five sites, character support, Hamming ball intersections, divisibility and the uniform error constants |
| [sectors.py](source/sectors.py) | One-copy level lists through nine sites, direct ranks at three and five, and alternating tensor identities |
| [lattices.py](source/lattices.py) | 225 index comparisons at the prime two using exact Hermite and Smith forms |

The numerical certificates verify arithmetic in the arguments. The general proofs, including the earlier lattice comparison and the fourfold intersection criterion, remain subject to mathematical review. No Lean verification is claimed.

For typesetting use Tectonic with the URW Base 35 fonts at the path in the TeX preamble, DejaVu Sans Mono, and Computer Modern fonts. The build in a Debian environment used the following command with a populated cache.

~~~sh
tectonic --only-cached -Z search-path=/usr/share/texlive/texmf-dist/fonts/type1/public/amsfonts/cm -Z search-path=/usr/share/texlive/texmf-dist/fonts/type1/public/amsfonts/cmextra --outdir . source/Actions.tex
~~~

[Previous note](../pair-geometry/) · [abc reconstruction](../) · [Project index](../../../README.md)
