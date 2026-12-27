# Eighteen repeated incidences suffice

[Paper](Eighteen.pdf) · [AMS-LaTeX manuscript](Eighteen.tex) · [Recursive SAC note](../../../recursive-sac/matroid-tensors/Cyclic-program.md) · [Earlier five-line proof](../five-lines/) · [Sufficient conditions](../ore-steps/)

AI-generated draft for independent review. This is a reduction, and the unrestricted equality in [Section 8, Question 5(c) of Bérczi et al.](https://arxiv.org/pdf/2507.10709v2) remains open.

## What the bound means

The two extra points lie on a common transversal of three concurrent lines. One of them has exactly 18 additional long lines missing the point of concurrency. Each additional line is a triple. A proof of the inclusion for this restricted family would settle the original question. No bound is claimed on the number of incidences at the other extra point or the size of the matroid. The choice of characteristic in the reduction is existential.

The draft relies on the earlier tower-to-ring transfer, the two-operator encoding and the incidence construction of Five-Lines. It gives the finite cyclic calculation, the recovery in a directly finite quotient ring, the masking identity and the extra incidence checks here.

## Reproduction

Run from this directory with Node.js and a TeX installation containing AMS-LaTeX, Latin Modern, geometry and hyperref.

```sh
node clock.js > observed.txt
diff -u clock.txt observed.txt
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Eighteen.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Eighteen.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Eighteen.tex
```

The JavaScript ran in V8 without dependencies. It uses 14 positions over the field with 2,048 elements, noncommuting two-by-two inputs and a clock polynomial of degree 154. It verifies the register updates and the recovery of all 16 products, then tests every pair of the 55 special matrices at one specialization. It does not enumerate the private additive cycles of the final matroid. The PDF was built from the accompanying source with three passes of pdfLaTeX. The logs matched a separate replay under Node.js.
