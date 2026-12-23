# What the height can see

**Integral digit tests and the recovery of Frobenius powers**  
MathSlop · 23 December 2026 · AI-assisted research draft for review

[Paper](Height-tests.pdf) · [Lean source guide](Sources.md) · [TeX](source/Height-tests.tex) · [Height checks](source/heights.py) · [Rank checks](source/ranks.py)

Can the global height in the public abc argument force ordinary arithmetic differentiation in the [polynomial digit models](../digit-jets/)? **The finite height law can measure the loss. It allows the loss to be positive.** The paper also shows exactly how many low-cost integral tests would rule out a delay.

**Follow-up** · [Pascal interpolation and Witt digits](../pascal/) extracts an integral basis from the division lemma, determines when a symmetric representative passes every local test and gives a quantitative criterion for repeated inputs.

## A graph records divisibility

Allow a nondecreasing extra Frobenius exponent $d_{p,i}$ on digit $i$ at prime $p$, with $d_{p,0}=0$. A positive exponent can erase a derivative while preserving arithmetic on perfect fields. We couple the primes by requiring the same integer-valued polynomial to meet the degree bound at every prime.

Suppose the ambient lattice $I$ has rank $N$, and the local passing spaces have dimensions $h_p$. Let $L$ be their simultaneous preimage. Write $g_r$ for the positive gcd of the $r$-minors of the inclusion of $L$ into $I$. In any adelic model over the rationals as defined in the [public Lean rewrite](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Defs.lean#L79-L93), use $G(u)$ for the graph $y=ux$. Theorems 1 and 2 give

$$
\lim_{k\to\infty}\frac{\eta(G(g_r^k))}{k}
=\log g_r=\sum_p\max(0,r-h_p)\log p.
$$

This is also the minimum asymptotic cost over nonzero outputs of repeated integral determinant pairings. At full rank it gives the logarithmic index from the previous paper. The uniform error before division by $k$ is bounded. The choice of the graphs is ours.

For a single binary jump with $d_{2,i}=1$ for every $i\ge1$, the full cost approaches **half a bit per coefficient**, while the graph inequality holds at every precision. The finite diagonal row comparison also attains equality. These examples isolate a limit of the height bound alone. They do not claim to reproduce the full Lean proof with changed Witt coordinates.

## Exactly how many tests suffice?

Use natural logs and write $C_r=\log g_r$. For each row below, $C_r=o(r)$ forces all delays to vanish for every fixed family of profiles precisely under the listed condition. If the condition fails, one binary jump can evade the test.

| Tests | Necessary and sufficient condition on the ranks |
| --- | --- |
| One variable, degree at most $D$ | $\limsup r_D/(D+1)>1/2$ |
| Ordered inputs, $m$ variables and degree at most $m$ | $\limsup (\log r_m)/m=\log 4$ |
| Permutation-invariant inputs at the same degree | $\limsup (\log r_m-\pi\sqrt{m/3})/\log m=+\infty$ |

For instance, a symmetric rank of order $\exp(\pi\sqrt{m/3}+(\log m)^2)$ suffices. This uses a vanishing fraction of the full symmetric rank. Section 15 gives a sufficient interpolation condition in terms of the volume of a family of integral tests.

## Two numbers locate every jump in a bounded profile

Fix a prime $p$. Let $P_{p,m}$ count the passing symmetric tests. Assume $s=\sup_i d_{p,i}<\infty$. Theorem 5 gives

$$
\log P_{p,m}=\alpha\sqrt m+\beta\log m+O(1).
$$

Recover $c=2\pi^2/(3\alpha^2)=p^s$ and form

$$
M=\frac{4c(\beta+1/2)+c-1}{p-1}.
$$

Exactly the missing positions in the increasing sequence $i+d_{p,i}$ carry ones in the base-$p$ expansion of $M$. For example, $p=2$, $c=4$ and $\beta=-1/16$ give $M=10=2^1+2^3$. The allowed positions start with $0,2,4,5$, so the exponents start with $0,1,2,2$ and stay at two. This inverse result uses exact asymptotic coefficients. A sufficiently late jump escapes any fixed finite computation.

## What remains open

The published Witt argument prescribes the coordinate weights. To recover them independently one would need a supply of small integral tests or a comparison to the local gains of the later filtration height. Section 14 gives the precise conditional implication. We have not derived that comparison, reconstructed a private theory or obtained another proof of abc.

## Reproduce

Run with Python 3.10 or newer from this directory. Both scripts use the standard library. The estimates in the rank table are rounded floating-point diagnostics.

~~~sh
set -e
for t in ranks heights
do
  python3 -B "source/$t.py" > "/tmp/height-tests-$t.json"
  diff -u "source/$t.json" "/tmp/height-tests-$t.json"
done
~~~

* [heights.py](source/heights.py) checks 8,544 minors, 660 ordinary lattice projection images and 115 local rank counts, with the [recorded output](source/heights.json).
* [ranks.py](source/ranks.py) checks exact coefficient inversion on 1,030 profiles and counts partitions through degree 8,192 in eight examples, with the [recorded output](source/ranks.json).

To rebuild the PDF with Tectonic, use the URW Base 35 paths in the preamble, DejaVu Sans Mono and a populated TeX cache.

~~~sh
tectonic --only-cached -Z search-path=/usr/share/texlive/texmf-dist/fonts/type1/public/amsfonts/cm -Z search-path=/usr/share/texlive/texmf-dist/fonts/type1/public/amsfonts/cmextra --outdir . source/Height-tests.tex
~~~

These are paper proofs with finite checks. The arguments in this draft have not been independently reviewed or verified in Lean. No priority claim is made.

[ABC reconstruction](../) · [MathSlop](../../../)
