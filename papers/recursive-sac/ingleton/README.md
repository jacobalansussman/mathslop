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
