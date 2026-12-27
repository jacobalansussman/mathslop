# Review guide for the two triangle drafts

27 December 2026. These are AI-assisted research drafts. No independent review or formal proof is claimed.

## Read the two thresholds separately

* **Eight positions** treats all laws whose 000 and 111 probabilities are both zero. The symmetric section mixes W and bit-flipped W. The coefficient of either can be at most the larger root in the unit interval of T⁴ − 5T³ + 12T² − 8T + 1, approximately 0.76300774383214.
* **Path comparison** treats W mixed with uniform noise on eight strings. It gives a comparison theorem for a class of mechanisms and an inequality for all mechanisms. The known construction at 0.60632429357911… is credited to the Eve–Nowicki manuscript. The unrestricted upper exclusion at 0.622070 is due to Don and coauthors. This work does not decide 0.61.
* The arithmetic triangle in the parent recursive SAC project is a separate question. We use its idea of retaining the full operator until closure. The proofs here use elementary probability, polynomial maps and Euclidean variation.

## Independent review priorities

1. Check that the same nearest-point normal can be used after replacing a two-color run. The argument first treats a nearest point to an exterior law and then takes limits. Arbitrarily selecting different normals before and after replacement would leave a gap.
2. Check the two branches in the proof where a swap price vanishes identically. Strict negative correlation at every middle color forces both colors of each pair to interlace.
3. Recompute the eight-position variation in cumulative coordinates. Its first derivative must vanish as a six-vector. Its second coefficient must pair positively with the same normal. The local-to-global step uses the fact that two interior draws and one exterior draw observe only a pair marginal of the interior ordering.
4. In the test for a missing order, check the branches where one endpoint has zero weight. In the radial test only the X draw is reset. The opposite pair keeps its comparison probability.
5. In the noisy W comparison check the denominators. The reference table has mass p′. Changing its score to the actual mass p produces two terms involving u. Omitting those terms changes the sign test. The conditional 1% estimate holds row by row, with independent sources and a coupling to the reference mechanism.

## Reproduce

From the extracted directory, use Python 3 with SymPy 1.14.0. The recorded run used Python 3.14.6 with assertions enabled. No numerical optimizer is needed.

~~~sh
python3 verify.py
python3 check_transfer.py
python3 test_profiles.py
python3 invariance.py
python3 profiles.py 1/4 1/12 1/12 1/4 1/4 1/12
python3 profiles.py 4/15 1/15 1/15 4/15 4/15 1/15
~~~

The first four outputs are in checks.txt. The final two commands return True and False respectively. The decision function accepts six exact fractions with total mass one. Use strings to preserve decimal input exactly.

| Order, smallest first | xyz | xzy | yxz | yzx | zxy | zyx |
| --- | --- | --- | --- | --- | --- | --- |
| Output ABC | 010 | 011 | 110 | 100 | 001 | 101 |

On the triangle use this ordering of the six cells only after establishing that 000 and 111 are absent. A positive answer records which part of the boundary test supplied feasibility. Root isolation checks intervals and individual roots. Symbolic expansion and finite regressions check algebra and the implementation. They cannot establish the geometric lemmas by themselves.

Compile each manuscript with a standard TeX distribution including AMS, Latin Modern, geometry, booktabs, xcolor and hyperref.

~~~sh
pdflatex -halt-on-error Eight-positions.tex
pdflatex -halt-on-error Eight-positions.tex
pdflatex -halt-on-error Path-comparison.tex
pdflatex -halt-on-error Path-comparison.tex
~~~
