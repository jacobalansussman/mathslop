# How much must split?

**Prime-power paths in a hypothetical odd perfect number**  
23 December 2026 · AI-assisted research draft for independent review

[Read the paper](Split-mass.pdf) · [Text source](source/Paper.md) · [Checks](source/checks.py) · [Expected output](source/results.json) · [Previous paper](../)

For a hypothetical odd perfect number $N$, each exact power $p^a$ contributes a divisor sum. For a regular row ($a$ even), an active output is a prime divisor $r$ of that sum for which $p$ has order greater than two modulo $r$. Include the whole power $p^a$ in $S$ precisely when the row has at least two distinct active outputs. Exclude the Euler component.

## Proposed bound

For every fixed $\varepsilon>0$ there is a constant $K_\varepsilon$ such that

$$
N^{4/19-\varepsilon}\le K_\varepsilon S.
$$

Thus along any unbounded sequence, the lower limit of $\log S/\log N$ would be at least $4/19$. It would be at least $5/17$ with Euler exponent greater than one, and at least $1/3$ with Euler exponent one and the Euler prime supplied directly by a regular split row. These are asymptotic bounds on a product. The draft supplies no count of split rows, usable numerical threshold, or proof of finiteness or nonexistence.

## What to review

| Pages | Argument | Key issue |
| --- | --- | --- |
| 2–5 | Distinct active outputs outside a finite list | Every odd prime row length is allowed. A Pell edge can survive at the start of a path. |
| 6–8 | Contract paths and retain the terminal that supplies each payment | The total return to a terminal's own path is negligible on the log scale. The proof clears denominators even when they cannot be inverted. |
| 9–11 | Improve the preliminary exponent $1/5$ | A fixed shortfall below $4/19$ forces the final three rows into two cases. Both violate resultant bounds. |
| 12 | Finite certificates | Recompute the modular resultants, discriminants, examples and rational margins. |
| 13 | Geometry of learning | All outgoing cuts miss the circulation space. In the real linear model, $m-n+k$ additional scalar readings are necessary and sufficient for the directions on a graph of $n$ vertices, $m$ edges and $k$ components. |
| 14 | Sources | The cited upstream verification covers the abc results. This paper's deductions are unformalized. |

## Reproduction

Use Python 3.10 or newer with assertions enabled and SymPy (tested with 1.14.0).

~~~sh
python3 source/checks.py > /tmp/mathslop-split.json
diff -u source/results.json /tmp/mathslop-split.json
~~~

The script also checks the cut identities on all 1,099 labelled simple graphs on one through five vertices. The path tests include composite intermediate values to exercise the integer identities. They are synthetic examples. None is claimed to be part of an odd perfect number.

Rebuild the PDF with the [original typesetting dependencies](../../README.md#reproduce) and the command below.

~~~sh
python3 source/build.py
~~~

[Cancellation project](../../../odd-perfect-numbers/12-Cancellation/) · [Geometry of representations](../../../geometry-of-representations/) · [Geometry of learning](https://github.com/jacobalansussman/mathslop/tree/e725cef03c2c8482eda46d7b4e9d99f9687d03ac/papers/geometry-of-learning/) · [abc reconstruction](../../)
