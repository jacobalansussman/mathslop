# Column comparisons for the Ingleton score

[HistoryProfiles.pdf](HistoryProfiles.pdf) · [LaTeX](HistoryProfiles.tex) · [Upper-bound certificate](links.json) · [History weights](weights.json) · [Sharpness witnesses](witnesses.json)

For every finite law, with $T=I(AB;CD)+I(C;D\mid AB)$, this draft gives

$$
 V\le \frac{204627895355917869148397924761}{1393988900340586077831107293614}T.
$$

The proof corrects a missing conditional information term in the older *Nine columns* argument. It uses separate transitions for the history and endpoint. The [initial repair](../ColumnLoss/) already recovers the previous upper bound. This paper adds an endpoint inequality and allows different column counts to constrain the same experiment. The positive terms use nine columns at stage zero and both six and seven columns in the discounted continuation.

The maximum of the stated scalar relaxation is proved exactly on two intervals across **every** column count. This does not establish the realizability of the formal assignments or the exact Ingleton supremum. The [recursive SAC companion](../../recursive-sac/ingleton/) addresses the conditional information still dropped in the bound.

Run `python3 -I verify.py` from the parent directory in a checkout. To run these checks on their own, unpack the [numbered archives](../archives/) together, and copy this directory into that extract next to Ledger, Feedback and the other supporting manuscripts. Run the following from the extract.

```sh
python3 -I HistoryProfiles/history.py
python3 -I HistoryProfiles/check.py
python3 -I HistoryProfiles/independent.py
```

The first program checks the history coefficients and the finite witnesses. The next two expand the stages in different entropy coordinates. The second expansion uses the seventeen-term form of the observation gap. The argument for 26 or more columns is analytic. All three programs use only the standard library. Build twice with `pdflatex -halt-on-error -no-shell-escape HistoryProfiles.tex`.
