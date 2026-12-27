# Intermediate spaces and equality cases for six-party Schmidt ranks

Recursive ATG Note 56 · Recursive SAC application · 27 December 2026

This package contains Routes.pdf, the AMS-LaTeX source Routes.tex, the shared schmidtnotes.sty file, check.py and checks.txt.

The original seven-term inequality is still open in this draft. Theorem 1 uses the earlier invertible reduction of [Note 34](https://github.com/jacobalansussman/mathslop/blob/5a48ecc60fb65d34651d634cac39e59df758d80c/papers/recursive-atg/schmidt/Invertible.pdf). It adds a construction making the four previously uncontrolled pair ranks maximal along with the four automatic ones. Section 3 applies the [ordered trace method](https://github.com/jacobalansussman/mathslop/blob/5a48ecc60fb65d34651d634cac39e59df758d80c/papers/recursive-sac/schmidt/Ordered.pdf) to an intermediate space of a triple cut. Theorem 4 proves the original inequality for a minimum triple rank in the balanced invertible format. Theorems 6 and 7 describe multiple minima. Theorem 9 rules out a shortcut using any one of the four comparisons. It does not disprove the original inequality.

## Reproduction

Use Python 3.9 or later, the standard library and a TeX distribution with pdfLaTeX, AMS classes, Latin Modern, geometry, booktabs, xcolor, hyperref and bookmark. Run from the extracted directory.

~~~sh
python3 check.py > reproduced.txt
diff -u checks.txt reproduced.txt
pdflatex -no-shell-escape -halt-on-error Routes.tex
pdflatex -no-shell-escape -halt-on-error Routes.tex
pdflatex -no-shell-escape -halt-on-error Routes.tex
~~~

The code uses elimination modulo 1009. The small randomized factorizations have a fixed seed and test identities in that field. The program separately constructs the integral example at q=2 by a fixed sum of five wire products. Its modular minors give lower bounds over the rationals. The ambient and subadditive upper bounds in the paper prove equality there. The general arguments have not been independently refereed or machine verified.

