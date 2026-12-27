# Four lines suffice for descent and five encode the full matroid tensor question

[Paper](Five-Lines.pdf) · [AMS-LaTeX](Five-Lines.tex) · [Recursive SAC note](../../../recursive-sac/matroid-tensors/Point-lifting.md) · [Research index](../)

AI-generated research draft, 27 December 2026. Independent review is pending. The unrestricted implication in [Bérczi et al., Section 8, Question 5(c)](https://arxiv.org/pdf/2507.10709v2) remains open.

## What the draft establishes

- Theorem 2.1 restores a deleted coordinate when the remaining direction operators commute. The original heights can be noncommuting. In simple connected rank three, at most four lines through one point suffice for field representability under the tensor hypothesis. Ordinary two-point lines count.
- Proposition 2.5 eliminates the heights altogether for five directions. The largest relative intersection of a projected basis kernel with the sum of forced relation spaces gives the optimum worst basis loss, allowing extension of the division ring. The non-Pappus example has a loss measured by a commutator.
- Theorem 1.1 and Sections 3–5 reduce both memberships to a rank-three family consisting of three concurrent lines and two other points. The latter points lie on a common transversal and each makes an ordinary line with the marked point. The number of points on the three lines is unbounded.
- Appendices A–D include the coordinate transfer from fractional tensor towers. Sections 3–5 adapt the separated cycles in [Multilinear characteristic sets of matroids](https://hexagonmath.org/pdf/2612.03102v1) to two nonconstant left multipliers and ranked rings.

## What remains

For every member of the five-line family that admits arbitrarily deep tensor towers, show that the infimum in (6) is zero, or exhibit one with a uniform positive gap over **all** matrix widths and division rings. A loss for every scalar solution, or for every tested matrix width, does not suffice. Width one over a noncommutative division ring can itself involve noncommuting directions.

## Checks

Run these commands in the paper directory with assertions enabled, Python 3.9 or later, a C++17 compiler and a LaTeX installation with the AMS classes and Latin Modern fonts.

~~~sh
set -e
python3 -I algebra.py > algebra.new
diff -u algebra.txt algebra.new
python3 -I defect.py > defect.new
diff -u defect.txt defect.new
c++ -std=c++17 -O3 -Wall -Wextra -pedantic incidence.cpp -o incidence
./incidence > incidence.new
diff -u incidence.txt incidence.new
for pass in 1 2 3
do
  pdflatex -halt-on-error -no-shell-escape -interaction=nonstopmode Five-Lines.tex
done
~~~

- [algebra.py](algebra.py) checks integer projectors, every matrix unit and the full diagonal recovery of 1, 2, 5 and 10 inputs, using shift lengths 2 through 5. [Output](algebra.txt)
- [defect.py](defect.py) builds the padded kernels directly from the two directions of the non-Pappus example. It checks all 51 bases avoiding point 1, including the commutator formula, for 208 scalar pairs over four finite prime fields, one explicit width-two pair over the field of order 13 and 160 additional pairs over the field of order 5. [Output](defect.txt)
- [incidence.cpp](incidence.cpp) builds a 475-point instance using noncommuting two-by-two matrices. It checks the lists $Xb_0-b_1=0$, $b_0-Yb_2=0$, $b_2-1=0$ with $b_0=Y$, $b_1=XY$, $b_2=I$. Over the prime field of order $2^{31}-1$, all 17,749,325 triples give the predicted ranks. This tests the incidence construction after the conversion to linear equations in heights. [Output](incidence.txt)

These checks exercise separate parts of the proof. They do not establish the general transfer or its approximation conclusion by computation. In particular, the large example uses a finite choice of the free parameters. The proof for arbitrary ranked solutions uses triangular submatrices of shifts instead.
