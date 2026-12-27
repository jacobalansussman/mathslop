# A bound for the Ingleton violation with dependent inputs

[Paper](InputDependence.pdf) · [TeX](InputDependence.tex) · [Exact check](dependent.py)

Let $V$ denote the positive-sign Ingleton violation. The [earlier bound](../HistoryProfiles/) was $V\le cT$ with $T=H(CD)-H(C\mid ABD)-H(D\mid ABC)$. For all finite laws we obtain

$$
V\le c\big(I(C;AB\mid D)+I(D;AB\mid C)\big)=c\big(T-I(C;D)\big),
\qquad c=\frac{204627895355917869148397924761}{1393988900340586077831107293614}.
$$

The dependence is preserved by leaving out one binning operation. In the recursive calculation each record transfer costs at most an extra $5I(C;D)$. The two stage multipliers absorb that charge exactly. This improves the bound for dependent inputs. The unrestricted numerical bracket remains the same.

Run `python3 -I verify.py` from the parent directory. The checker uses both coordinate systems from HistoryProfiles, removes the independence relations in the second expansion and tests two deliberate errors. It does not establish the analytic sampling or limit arguments. Build twice with `pdflatex -halt-on-error -no-shell-escape InputDependence.tex`.

The [counting application](../ShiftDeletion/) gives the corresponding sharp dependence on the fraction of removed shifts.
