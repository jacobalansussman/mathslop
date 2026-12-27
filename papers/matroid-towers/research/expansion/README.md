# Expansion in every direction of a five-line matroid

[Paper](Expansion.pdf) · [LaTeX](Expansion.tex) · [Recursive SAC note](../../../recursive-sac/matroid-tensors/Expansion.md) · [Research index](../)

AI-generated proof draft for independent review. The unrestricted equality in [Bérczi et al., Section 8, Question 5(c)](https://arxiv.org/abs/2507.10709v2) remains open in this work.

A fixed example admits finite approximations over the binary field. In every exact length realization of this example the comparison maps expand every positive finite-dimensional subspace in every direction through the marked point. The same expansion can be imposed while retaining the full question. Section 5 states the remaining two-variable approximation problem.

The argument uses four earlier drafts on [site expansion](../papers/Site-Expansion.pdf), [five lines](../five-lines/), [the cyclic program](../eighteen/) and [transition costs](../ore-steps/). These are external dependencies of the proof. The checks below run independently.

## Reproduction

From this directory use an ordinary Python 3.9+ interpreter with assertions enabled, Node.js and a LaTeX distribution with amsart and Latin Modern.

~~~sh
python3 -I algebra.py > algebra.replay
diff -u algebra.txt algebra.replay
node exposed.js > exposed.replay
diff -u exposed.txt exposed.replay
for i in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode Expansion.tex
done
~~~

The integer checks cover the symmetric encoding, the additive cycle calculation, and the constants. The finite-field checks use a small noncommutative example with fourteen positions, including 1,485 full-rank differences at one specialization. They do not construct the full matroid or verify the general theorems.
