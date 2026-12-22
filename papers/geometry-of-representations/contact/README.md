# How a Compatibility Cost Vanishes

[Note 9](../Contact.pdf) · [Three-stage formula in Note 6](../Two-switches.pdf) · [Series](../README.md)

A precise threshold can coexist with a horizontal tangent. The draft studies both the location of the zero set and the size of the penalty just beyond it.

## Storage with zero errors

The encoder knows an entire block of triples. A receiver sees a color, a free middle symbol and a different final color in succession. Each alphabet has three symbols. Let $E$ be the optimal limiting peak storage per triple minus the interval lower bound. Write $L=\log_2 3$, $J=L-1$ and $\eta=J/L$. For packet rates $u,v$ let $x=L-u$ and $y=L-v$.

By [Note 6, pp. 14–16](../Two-switches.pdf), the positive region in the square $0\le x,y\le L$ is the open triangle with corners $(0,0),(L,J),(J,L)$. Note 9 derives the following local behavior.

| Approach from inside | Leading extra cost |
| --- | --- |
| $d=u+v-1$ tends to zero with $u,v\le1$ | $E\sim d/\log_2(1/d)$ |
| $d=y-\eta x$ tends to zero for fixed $0<x<L$ | $E\sim Ld/\log_2(1/d)$ |
| $d=x-\eta y$ tends to zero for fixed $0<y<L$ | $E\sim Ld/\log_2(1/d)$ |
| $x=y=t$ tends to zero | $E=t/3+O(t^2)$ |

The first three limits give a zero first derivative across each open edge. They rule out a finite quadratic Taylor expansion. The last row gives a positive directional slope at the origin. Pages 9–10 extend the first row to every fixed number of colors at least three, including an additional inequality needed at each interior corner of the rectangle boundary.

## A separate question about incidence

On a finite table of allowed pairs, maximize a positive weighted sum of marginal entropies with a small mutual information allowance. At allowance zero, a maximizing law is uniform on a complete rectangle. If an outside row or column touches part of some maximizing rectangle, the least mutual information for a small gain has zero initial slope. If all maximizing rectangles are isolated with other edges present, the initial slope is positive. A table consisting of just one rectangle admits no gain.

Page 11 gives a dense random model and a sparse random model with opposite typical outcomes. The theorem for a table allows every input law on its support. Its application to the storage problem also requires the operational formula and a relabeling argument. The results do not decide the four-stage single-swap rate from [Note 8](../Transport.pdf).

## Reproduce

Run with Python 3.11 or later. The checks use only the standard library. The archived results were produced with Python 3.12.

```sh
python3 -O check.py > actual.json
diff -u results.json actual.json
python3 -m pip install -r requirements.txt
python3 paper.py
```

The first two commands reproduce the [output](results.json) and compare it with the archive. The last two rebuild the PDF. The [ZIP](../Contact-checks.zip) contains the source, data, dependency list and this guide.

- The polynomial expansion on page 8 and classification of all 511 nonempty labeled three-by-three tables use integer arithmetic. The graph counts refer to equal weights.
- The remaining examples use 70-digit decimal arithmetic. They test 900 normals for 3 through 32 colors and evaluate the three explicit constructions directly from their probability laws. The parameter $s$ in the final table is the construction parameter on the indicated page. The values illustrate the limits and do not certify asymptotic error constants.
- The proofs in the paper establish the general results conditional on the earlier three-stage rate formula where used. These checks do not formally verify those proofs.

AI-assisted research draft for independent review. No priority claim.
