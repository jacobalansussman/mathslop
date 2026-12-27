# Six subspaces in cyclic order and the compatibility of quotient diagrams

**Research draft, 27 December 2026. The unrestricted polyhedrality question remains open.**

[Two-page proof summary (PDF)](Branch-Summary.pdf) · [Full AMS-LaTeX manuscript](Branch-Compatibility.tex) · [Preamble](head.tex) · [Standalone checker and certificates](check.js) · [Expected output](verified.txt) · [Review bundle](Branch-Compatibility-review.zip)

## Main result

There is a single shared numerical lift of a six-variable table for which every fixed list of disjoint blocks and every degree admits a commutative diagram realizing all prescribed map ranks. After scaling by two these realizations work over every field. There cannot be an underlying arrangement, even in the closed conic hull. The obstruction is an Ingleton inequality in a quotient shared between several branches. Two 720-element orbits of facets certify the separation. We make no priority claim for the individual facets.

The failure persists if one simultaneously requires the average under **every nontrivial subgroup** of the six label permutations to lie in the true cone. The proof uses 62 tight binary tables per facet representative. The same construction works with binary realizations for all those averages after a common scaling. The perturbed witness for this second assertion is different from the cyclic witness used to prove the first.

## Reproduce the result

Run the following from this directory with a modern Node.js installation. No package installation, network access or optimization software is needed.

```sh
node check.js > run.txt
diff -u verified.txt run.txt
pdflatex -no-shell-escape -halt-on-error Branch-Compatibility.tex
pdflatex -no-shell-escape -halt-on-error Branch-Compatibility.tex
```

The checker also runs as plain JavaScript in a modern V8 runtime. It contains all data. Label bits in order are 1, 2, 4, 8, 16, 32. The generator uses the minimum mask in each rotation orbit and sorts disjoint blocks before canonicalizing. Supports in the four-cube are bit sets of vertex masks in increasing order on the unused labels.

The nine-term cyclic proof, the two block-matrix constructions in dimensions 18 and 27, the proofs of their extremality, the 12-term unrestricted inequality, the 20,987-row lift and the two binary tight spans are all checked here. The general facts about complexes, support diagrams, projection and closed cones are mathematical arguments in the manuscript.

## Scope of the enumeration

A separate computation for the 13-dimensional cyclic section returned 169 facets and 157 extreme rays. Its local integer and finite-field checks passed. The complete enumeration files were unavailable during publication. Treat those counts as provisional pending release of that certificate. **No theorem in this manuscript depends on those counts.** In particular, the two block constructions have separate proofs of extremality in this bundle. The full manuscript is released as TeX source. Compilation has not been verified for this revision.

The previous [ordered-map paper and checks](../sac/) introduce the rank lift. [Method notes](../../recursive-sac/six-variable-linear-rank/) describe which part of the compatibility calculation carries over.
