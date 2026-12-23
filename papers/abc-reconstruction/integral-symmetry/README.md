# Symmetry and the choice of lattice

**Integral representations of the tensor majority family**  
MathSlop · 23 December 2026 · AI-assisted research draft for review

[20-page paper](Symmetry.pdf) · [TeX](source/Symmetry.tex) · [Integer certificate](source/certificate.py) · [Lattice examples](source/lattices.py) · [Construction checks](source/checks.py)

Can we keep every symmetry of the three-line tensor model while satisfying its common arithmetic inequality? The answer depends on which rational subspaces must survive.

| What must survive | Result in this draft |
| --- | --- |
| All original majority spaces, with any finite multiplicity | Impossible at 53,567 sites. Every full lattice fails at least one of 24 relabelings. A symmetric lattice fails all 24. |
| Disjoint spaces for words differing everywhere and the maximal average of the ball intersections in Section 10 | These data already force the entire rational arrangement. Under the local assumptions of Section 9 the same obstruction applies. |
| Half ranks, full site symmetry and all pair intersection ranks within 0.014027 of the original normalized values | Possible at every odd length for every full integer column test. The construction averages over all subsets of size $\min(n,327)$. |
| Recovery of the original arrangement by sums and intersections inside the modified model | Possible with the same pair guarantee. The arithmetic bound can fail after restriction to the recovered space. |
| Exact pair ranks in arbitrary representations with different higher intersections | Open here. Section 16 rules out the strategy of mixing increasing Boolean rules on tensor copies. |

**Follow-up.** [When pair ranks force majority](../pair-geometry/) gives a fourfold intersection criterion under exact pair ranks. It rules out the usual tensor action even when all higher intersections are allowed to change, and tests alternatives built from signed parity rules.

## Why mixing copies cannot fix the original model

The recursive index formula compares the input lattices with the two nonzero kernels. Averaging over 24 relabelings turns the remaining calculation into a symmetric submodular cut problem with eight distinguished patterns and six others. The ordinary lattice minimizes the average separately at every prime, including 3. This also bounds the worst relabeling. The argument allows the symmetries to act on the copies and even applies when the lattice has no symmetry.

At block sizes 39,327, 7,120 and 7,120 the new last column lowers the allowed budget while leaving the index costs unchanged. The [rational bounds](source/certificate.json) give at least 5.26687643 bits per dimension against at most 5.26682594. The first failure for the original family remains somewhere between 329 and 53,567 inclusive.

The [small example](source/lattices.json) shows why testing one labeling is misleading. A lattice change takes the index product from 64 to 16 on four tests but to 256 on eight others. A second example uses the trace modulo five on endomorphisms to allow a nontrivial action on the copies.

## How to recover the exact component

In the modified model, each summand uses only a subset of sites for its majority vote. Site permutations move those summands. A small share of full majority copies can be added while keeping the arithmetic bound. To recover them, intersect the marked spaces in every Hamming ball of radius $(n-1)/2$ and sum the resulting intersections over the centers. The sampled parts disappear. Intersecting the remaining space with each original input recovers its full majority part.

At the witness length, a full share of 1/10,000 works alongside the 327-site sample with the stated pair guarantee. A share of 73/1,000 works with a one-site sample if the pair guarantee is dropped. These are sufficient shares. The construction can be extremely large and gives no optimality claim for either value.

## Scope and dependencies

The arithmetic test here is the finite row and entropy inequality using one allocation across primes. The paper does not construct a complete absolute shtuka or identify an unpublished theory. It gives mathematical arguments and reproducible calculations. The general proofs have not been verified in Lean.

- [One height across all primes](../adelic-geometry/) supplies the height estimate and kernel bound.
- [Four spaces break the bound](../kernel-obstruction/) develops the original determinant computation.
- [What survives reduction](../residue-ranks/) gives a repair for a fixed tuple and links to the [formal source guide](../residue-ranks/Sources.md).
- [Ulam.AI's exposition](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf) gives the arithmetic framework used in Sections 9–13. The majority rank condition is an additional assumption. Section 19 of the paper gives the other references.

## Reproduce

Run from this directory with Python 3.10 or later. The first two scripts use only the standard library. The third needs SymPy 1.14.0. Run with assertions enabled.

```sh
set -eu
outdir=$(mktemp -d)
for name in certificate checks lattices
do
    python3 -B "source/$name.py" > "$outdir/$name.json"
    diff -u "source/$name.json" "$outdir/$name.json"
done
```

- [certificate.py](source/certificate.py) uses rational enclosures for binomial walks, factorial ratios and binary entropy. It avoids constructing the full tensor matrix.
- [checks.py](source/checks.py) compares against 108 small walk sums, 1,300 pair computations and 1,401 logarithm floors. It checks sign patterns, the height mixtures, the uniform error bound and ball recovery, including direct elimination in characteristic two. [Results](source/checks.json)
- [lattices.py](source/lattices.py) compares the kernel formula with Hermite and Smith normal forms on the relabeled examples. [Results](source/lattices.json)

To rebuild the PDF, use Tectonic with the URW Base 35 OpenType fonts and DejaVu Sans Mono. The TeX file uses the Debian URW font path. Adjust the `\urw` definition if needed.

```sh
tectonic --outdir . source/Symmetry.tex
```

[Research track](../) · [Project index](../../../)
