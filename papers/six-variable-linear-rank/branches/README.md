# Six subspaces in cyclic order and the compatibility of quotient diagrams

**Research draft, 27 December 2026. The unrestricted polyhedrality question remains open.**

[Full paper (PDF)](Branch-Compatibility.pdf) · [Two-page proof summary (PDF)](Branch-Summary.pdf) · [Full AMS-LaTeX manuscript](Branch-Compatibility.tex) · [Preamble](head.tex) · [Standalone checker and certificates](check.js) · [Expected output](verified.txt) · [Review bundle](Branch-Compatibility-review.zip)

## Main result

There is a single shared numerical lift of a six-variable table for which every fixed list of disjoint blocks and every degree admits a commutative diagram realizing all prescribed map ranks. After scaling by two these realizations work over every field. There cannot be an underlying arrangement, even in the closed conic hull. The obstruction is an Ingleton inequality in a quotient shared between several branches. Two 720-element orbits of facets certify the separation. We make no priority claim for the individual facets.

The failure persists if one simultaneously requires the average under **every nontrivial subgroup** of the six label permutations to lie in the true cone. The proof uses 62 tight binary tables per facet representative. The same construction works with binary realizations for all those averages after a common scaling. The perturbed witness for this second assertion is different from the cyclic witness used to prove the first.

## Complete cyclic section

The cyclic section has dimension 13, with exactly **169 facets and 157 extreme rays**. The 71 reflection-invariant rays and 86 oriented rays are certified by finite-field matrices, rotation sums and duality. The exact section is obtained by requiring the ordered numerical test for a table and its dual and adjoining four individually necessary inequalities from the shared quotient of the alternating triples. This classification concerns the section fixed by the six-cycle.

[Normals and rays](finalcone.json) · [Enumeration checker](check.py) · [Enumeration log](enumeration.txt) · [SHA-256 manifest](SHA256SUMS)

## Reproduce the result

Run the following from this directory with modern Node.js and Python 3.10 or later. No package installation, network access or optimization software is needed.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B check.py > run-python.txt
diff -u enumeration.txt run-python.txt
node check.js > run.txt
diff -u verified.txt run.txt
pdflatex -no-shell-escape -halt-on-error Branch-Compatibility.tex
pdflatex -no-shell-escape -halt-on-error Branch-Compatibility.tex
```

The checker also runs as plain JavaScript in a modern V8 runtime. It contains all data. Label bits in order are 1, 2, 4, 8, 16, 32. The generator uses the minimum mask in each rotation orbit and sorts disjoint blocks before canonicalizing. Supports in the four-cube are bit sets of vertex masks in increasing order on the unused labels.

The nine-term cyclic proof, the two block-matrix constructions in dimensions 18 and 27, the proofs of their extremality, the 12-term unrestricted inequality, the 20,987-row lift and the two binary tight spans are all checked here. The general facts about complexes, support diagrams, projection and closed cones are mathematical arguments in the manuscript.

## Certificate map

* `finalcone.json` gives [inward normals, primitive rays] in the coordinate order of equation (2). The order is A, AB, AC, AD, ABC, ABD, ACD, ACE, ABCD, ABCE, ABDE, ABCDE, ABCDEF.
* `combo.json` gives row combinations for 57 representatives. Each term is [row index, positive numerator, positive denominator]. The null entry marks the four remaining cuts proved in the manuscript. `proof170.json` is a second proof of the preliminary form g used for those cuts.
* `model.py`, `paths.py`, `fork.py` and `extra.py` generate the numerical tests. `enumerate_cone.py` implements integer double description and exact rank. The Python checker rebuilds all rows from their defining operations.
* `D-matrices.json` stores [source index, ambient dimension, six column groups] over the field of order 101. One of these 72 reflection-invariant profiles is redundant in the cyclic section. `seeds.json` uses [prime, ambient dimension, six column groups] for the remaining constructions.
* `branches.json` and `stock.json` let the Python checker repeat the full facet check and test four lifts. The standalone JavaScript checker separately supplies the two binary tight bases and a diagram certificate for the table in the paper and its dual.

No independent peer review or proof-assistant verification is claimed. The earlier two-page summary focuses on the branch result. The full paper contains the complete cyclic theorem.

The previous [ordered-map paper and checks](../sac/) introduce the rank lift. [Method notes](../../recursive-sac/six-variable-linear-rank/) describe which part of the compatibility calculation carries over.
