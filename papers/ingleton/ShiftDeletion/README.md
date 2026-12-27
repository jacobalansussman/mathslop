# A deletion criterion for the normalized Ingleton violation

[Paper](ShiftDeletion.pdf) · [TeX](ShiftDeletion.tex) · [Finite checks](counts.py)

Take a nonempty subset $S$ of a finite group of order $N$. In every intersection $S\cap wS$ count ordered pairs whose shift $x^{-1}x'$ lies outside one common list of forbidden shifts. Allow a separate deletion of fewer than $b$ vertices in each intersection before counting, as in equations (1) and (2).

* The original bound $M\le s$ is equivalent to a uniform bound on the resulting normalized count after removing half the shifts, with the list chosen for each group and subset.
* The [dependent-input bound](../InputDependence/) gives one ordering that works simultaneously at every deletion size. At the certified upper coefficient the exponent of $N/(j+1)$ is sharp. A singleton forces it.
* Restricting the matrix entries to three separate factors has sharp threshold $1/4$. The proof identifies the rare vertices hidden by that restriction.

Run `python3 -I counts.py`. It tests every nonempty subset of the cyclic groups through order seven and the symmetric group on three letters at $s=1/6$, with integer upper rounding and a subset recurrence over all common orderings. It also checks the two intersection forms on the symmetric groups on five and six letters, and the trace identities on the noncommutative group of order six. The examples support the calculations. The general statements require the proofs in the paper. Build twice with `pdflatex -halt-on-error -no-shell-escape ShiftDeletion.tex`.
