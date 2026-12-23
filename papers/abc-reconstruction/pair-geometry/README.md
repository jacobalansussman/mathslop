# When pair ranks force majority

**A four-space criterion for exact reconstruction in the three-letter model**  
MathSlop · 23 December 2026 · AI-assisted research draft for review

[19-page paper](Pairs.pdf) · [TeX](source/Pairs.tex) · [Cube checks](source/checks.py) · [Five-site examples](source/layers.py)

Can we preserve the exact normalized pair intersection ranks of the tensor majority family, keep full symmetry, and satisfy the finite arithmetic inequality in [the previous note](../integral-symmetry/)? This paper narrows the possibilities. **The unrestricted problem remains open.**

**[Follow-up on the symmetry action](../action-geometry/)** — At 53,567 sites the new draft proves rigidity through 10,000 times the ordinary tensor dimension, and a positive lower bound on the checkerboard fraction in a hypothetical arithmetic solution of arbitrary finite dimension.

## A local test of the whole representation

Choose two letters at each site and denote the resulting binary labels by sign vectors. Write $x^i$ for flipping site $i$ and $-x$ for reversing all signs. The decisive extra measurement is

$$
\gamma=\frac{1}{\dim W}\dim\left(U_x\cap U_{x^{ij}}\cap U_{-x^i}\cap U_{-x^j}\right).
$$

With exact pair ranks and the full site and letter symmetries, this number is independent of the square. It measures the mass of one checkerboard pattern. When it vanishes, the entire rational arrangement must be the original tensor majority family up to copies. The [previous orbit bound](../integral-symmetry/) then rules out every full lattice at 53,567 factors. Binary-frame triple intersections are already fixed by the pair data and symmetry.

If the number is positive, each three-letter cycle at each site needs all three complex eigenvalues, each with multiplicity at least $\gamma\dim W$. In particular **the usual tensor action cannot work even if the higher intersections are freely redesigned**. This conclusion allows arbitrary multiplicity with trivial action of that site cycle on the copies. More general actions can have the required eigenvalues.

## Why changing the representation is hard

A binary frame always splits into simultaneous coordinate spaces. Each nonzero space gives an odd Boolean rule telling us which labels contain it.

| Candidate | Outcome |
| --- | --- |
| No checkerboard on any square | The edge count forces a translated majority on every coordinate. |
| Signed parities weighted by the squared Walsh coefficients of majority | Exact pairs, binary symmetry and the arithmetic bound all hold on one binary cube. These frames cannot be assembled with full ternary symmetry. |
| Mixtures of signed parities and rules with no evenly split square | For odd lengths at least seven, full symmetry and exact pairs force ordinary majority. |
| Every rule differs from a signed odd parity on less than one eighth of its inputs | Impossible. Sums and intersections would recover a forbidden parity arrangement. |

At five sites, two explicit binary mixtures reproduce the same pair data. The first violates an equality forced by the third letter. The second passes all 90 conditional equalities and 22,950 single-intersection inequalities tested. Its 192 rules each differ from a signed character on just two of 32 inputs, so the decoding argument still rules it out.

## Reading guide

| Sections | Argument |
| --- | --- |
| 1–2 | Exact ranks and the earlier arithmetic obstruction |
| 3–6 | Simultaneous coordinates, the square test and recovery of the tensor |
| 7–8 | Commuting projections and the three eigenvalue requirements |
| 9–13 | The binary parity construction and the dimension contradiction over three letters |
| 14–15 | A linear restriction on atom masses and two explicit five-site examples |
| 16–18 | Decoding within distance one eighth, checks and remaining questions |

## Reproduce

Use Python 3.10 or later with assertions enabled. The programs use only the standard library. Run from this directory.

```sh
set -eu
outdir=$(mktemp -d)
for name in checks layers
do
    python3 -B "source/$name.py" > "$outdir/$name.json"
    diff -u "source/$name.json" "$outdir/$name.json"
done
python3 -B ../integral-symmetry/source/certificate.py > "$outdir/gap.json"
diff -u ../integral-symmetry/source/certificate.json "$outdir/gap.json"
```

- [checks.py](source/checks.py) exhausts odd sign rules on three and five sites, checks Walsh counts through 15 sites, and tests the layer and graph calculations. [Results](source/checks.json)
- [layers.py](source/layers.py) constructs both mixtures, checks the rank constraints and tests both decoding implications for Example 2. [Results](source/layers.json)

Build the PDF with `tectonic --outdir . source/Pairs.tex`. The TeX source uses URW Base 35 OpenType fonts at their Debian path and DejaVu Sans Mono.

The arithmetic conclusion depends on [Symmetry and the choice of lattice](../integral-symmetry/) and the binary coordinate bound in [One height across all primes](../adelic-geometry/). The checks test finite examples and numerical claims. The proofs are drafts and have not been verified in Lean. This work does not reconstruct the full arithmetic structure behind an abc proof.

[Research track](../) · [Project index](../../../)
