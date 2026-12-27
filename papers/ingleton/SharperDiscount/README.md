# A sharper discount for the normalized Ingleton violation

[Paper](SharperDiscount.pdf) · [LaTeX](SharperDiscount.tex) · [Exact replay](verify.py)

Using a discount of $16/3539$ with the [corrected column proof](../HistoryProfiles/) and [dependent-input transfer](../InputDependence/), we obtain

$$
 V\le \frac{30692449667663623017577378043}{209086518172743861009326103218}
 \left[I(C;AB\mid D)+I(D;AB\mid C)\right].
$$

The previous coefficient decreases by approximately $8.5841\times10^{-16}$. The two [stage sums](stage0.json) and [continuation sum](stage1.json) use [new weights](links.json). They imply the same improvement for the original normalization by joint entropy. The [common-shift estimate](../ShiftDeletion/) also extends to the new coefficient. The numerical gap to the lower bound is still about $0.035109$.

Run `python3 -I verify.py` in the parent Ingleton directory to reproduce all checks. For the new calculation alone, extract the archives as described there, place this directory and HistoryProfiles alongside Tilt, Feedback, Ledger and Return, and run `python3 -I SharperDiscount/verify.py` from that extract. The two replay methods use only integer or rational calculations for the certificate. The proof of the sampling steps and the reduction to finite laws remains analytic.
