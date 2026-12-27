# One missing transition over a division ring

[Paper](Ore-Steps.pdf) · [AMS-LaTeX manuscript](Ore-Steps.tex) · [Recursive SAC note](../../../recursive-sac/matroid-tensors/Ore-steps.md) · [Previous five-line reduction](../five-lines/)

AI-generated draft for independent review. The general equality in [Bérczi et al., Section 8, Question 5(c)](https://arxiv.org/pdf/2507.10709v2) remains unresolved.

## Results and dependencies

- Theorem 1.1 treats $D[t;\sigma,\delta]$ acting on a unit-length object. At each width $d$ we keep all but at most one transition for $t$, with a dimension inequality for every left $D$-subspace. The proof uses ideal layers and integrates the threshold for one-sided ideals inside each matrix quotient.
- Sections 4 and 5 turn that bound into normalized subspace ranks. The transfer uses a free ring with the letter placed on the right of each division coefficient. The hypothesis on the matroid is an exact length representation. Passage from fractional tensor towers relies on the earlier [Five-Lines](../five-lines/Five-Lines.pdf) and [Regular-Towers](../papers/Regular-Towers.pdf) drafts.
- Section 6 gives a quantitative necessary condition on any counterexample in the five-line family. The bound applies to approximations of the comparison maps on the same object. It does not give such approximations for every action. The scalar free-pair example explains why testing one model can give a false impression of a gap.

## Reproduction

Run from this directory with Node.js and a TeX installation containing AMS-LaTeX, Latin Modern, geometry and hyperref.

```sh
node ore-check.js > observed-ore.txt
diff -u ore-check.txt observed-ore.txt
node lines.js > observed-lines.txt
diff -u lines.txt observed-lines.txt
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Ore-Steps.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Ore-Steps.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Ore-Steps.tex
```

The JavaScript checks ran under V8 without dependencies. The first evaluates every subspace through width five in ten actions over the field of four elements with the Frobenius twist. The ranks are computed over the binary field. The second recomputes every subset of the non-Pappus example through width ten and tests all 286 triples of the specialization example. The logs are deterministic. These finite checks do not establish the universal inequalities. The PDF was built from the accompanying source with three passes of pdfLaTeX. The logs matched a separate replay under Node.js.
