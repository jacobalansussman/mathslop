# Recursive SAC and conditional resampling

[ClosingPaths.pdf](ClosingPaths.pdf) · [LaTeX](ClosingPaths.tex) · [Rational example](trace.py)

The [triangle manuscript](../README.md) suggests keeping the two endpoint maps of a path until a closing map is available. In the normalized Ingleton experiment the endpoints are two retained columns. Their conditional joint law supplies the closing map. These are finite probability kernels. The arithmetic Riemann–Roch result is not a premise.

For the retired column $C$ and two survivors $X,Y$, remove the constant vectors from their normalized pair tables to obtain $D$. The comparison gives

$$
I(C;XY)\ge I(C;X)+I(C;Y)-\log\big(1+\operatorname{tr}(D_{CX}D_{XY}D_{YC})\big).
$$

Use the matrices on each conditional fibre before averaging. Keeping only pairwise mutual informations loses the sign. In the two binary examples all three pairwise entropies agree while the two normalizers are $63/64$ and $65/64$. The optimized cycle formula gives the exact lower envelope determined by the prescribed pair marginals.

[Application to Ingleton](../../ingleton/HistoryProfiles/) gives positive weights for the residuals on which these tests operate. The numerical bound uses nonnegativity of the residuals. A uniform quantitative gain from their trace estimates is still open.

Run `python3 -I trace.py` for the two exact examples. Build the manuscript twice with `pdflatex -halt-on-error -no-shell-escape ClosingPaths.tex`.

## Common shifts and a trace on a finite group

The [new counting paper](../../ingleton/ShiftDeletion/ShiftDeletion.pdf) uses the same principle of retaining both endpoints. The two endpoints of an allowed pair in $S\cap wS$ are $x$ and $xz$. Extend its weight vector $u_w$ by zero. Then

$$
F_z=\operatorname{tr}\!\left(\Big[\sum_w u_wu_w^{\mathsf T}\Big] R_z\right),
\qquad (R_z f)(x)=f(xz).
$$

For any list of shifts, $[F_{z_i^{-1}z_j}]_{ij}$ is positive semidefinite. Order the shifts by decreasing $F_z$. The proof uses one such order at every deletion size. Independent powers in the converse turn a strict entropy violation into a family that defeats every common list of the prescribed size.

The [permutation example](../../ingleton/ShiftDeletion/) shows exactly where three separate weights lose information. In the affected intersections, deleting a fraction $1/(a-2)$ of vertices removes all pairs with disjoint underlying two-element sets. Any weight built as a product of functions of $x$, $w^{-1}x$ and $w$ alone is limited to $1/4$ in the proposed test. See [counts.py](../../ingleton/ShiftDeletion/counts.py) for finite checks.

A second consequence of retaining information across the recursion is the [dependent-input bound](../../ingleton/InputDependence/). The previously discarded input mutual information has a cost at each transfer. Accounting for the same value in both stage sums pays this cost and leaves the full subtraction in the theorem. These are finite entropy and matrix arguments motivated by the recursive SAC work. They do not invoke an arithmetic Riemann–Roch theorem.

The [refined discount](../../ingleton/SharperDiscount/) uses $16/3539$ as the ratio between successive history weights. It decreases the rational upper coefficient by about $8.58\times10^{-16}$ and preserves the full dependence subtraction. The improvement comes from changing the recursive weights. No improvement is attributed to the trace inequality alone.
