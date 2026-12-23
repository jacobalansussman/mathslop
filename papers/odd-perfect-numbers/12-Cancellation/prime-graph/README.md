# How many cycles must an odd perfect number have?

**MathSlop · 23 December 2026 · AI-assisted proof draft for independent review**

[11-page paper](Prime-graph.pdf) · [TeX](Prime-graph.tex) · [Exact checks](verify.py) · [Output](checks.log) · [Review bundle](Prime-graph-checks.zip) · [Cancellation series](../README.md)

Suppose $N$ is odd and $\sigma(N)=2N$. Take one vertex for each distinct prime. Draw a link $p\to q$ when $q$ divides $\sigma(p^{v_p(N)})$. To count cycles, ignore direction and count each pair of neighbors once, even when they supply each other. Put $k=\omega(N)$ and let $c=|E|-k+1$ be the number of edges beyond a spanning tree.

## Main implication

$$
\boxed{\omega(N)\le141c.}
$$

For example, 1,000 distinct primes would require at least eight independent cycles. A reciprocal pair by itself contributes one undirected edge and no cycle. By [Nielsen’s bound](https://mathdept.byu.edu/~pace/BestBound_web.pdf), bounding the cycle rank would bound $N$. The result leaves the case of unbounded cycle rank open.

| Result in the draft | Pages |
| --- | --- |
| A path of regular degree-two vertices with all internal links reciprocal has at most **19** vertices. | 2–6 |
| With one-way links allowed and 3 excluded, the bound is **27**. | 7 |
| Each regular leaf requires at least two units of aggregate degree above two. Suppressing paths now gives the cycle bound. | 8–9 |
| With at most two reciprocal choices per source, $r$ omitted directed links imply $k\le40r+10$. | 10 |
| For odd $m$ with reduced abundancy $2U/D\le2$ and $U$ odd, $\omega(m)\le20(1+2r+\Omega(U)+\omega(D))$ with $r$ the minimum internal two-choice omission count. | 10 |

A regular prime has even exponent. Degree means the number of distinct neighbors. The last estimate applies to the square-numerator project, but does not prove its conjecture.

## What changed

[FM48](../Two-reciprocal-returns-2026-12-23-FM48.md) bounded a path using the sizes of three of its primes. Here the bound is uniform in all primes and exponents. The idea from the [reconstruction work](../../../abc-reconstruction/action-geometry/) is to ask what survives when the same object is observed in two ways. For neighbors $w,y$ of $x$, the identity $S_x=w y^{b-1}$ and the returns from both sides give a particularly useful quotient

$$
R=w/y^2,\qquad R\equiv1\pmod x,\qquad R^{b-1}\equiv(1-x)^2\pmod{x^{a-1}}.
$$

Here $a$ is the exponent at $x$, both neighbors have exponent $b$, and the larger incoming payment at $x$ comes from $w$. A quadratic Padé approximation turns this congruence into a divisibility by $x^5$ when $a\ge6$. The same condition two steps later conflicts with the spacing of distinct primes in one residue class. The proof deals separately with exponents two and four.

The cycle count also needs the [ASN2](../Exponent-concentration-2026-12-23-ASN2.md) leaf argument. A branch of degree three carrying a leaf can appear to cancel that leaf in the degree sum. Looking one power deeper at both neighboring rows forces extra branching elsewhere. The paper includes the example $3^2,13^8$.

[FM49](../One-way-links-2026-12-23-FM49.md) counts only one-way links. In the two-choice estimate here, $r$ also includes excess reciprocal links. The cycle bound does not assume a limit on reciprocal degree. It does not prove finiteness for a bounded number of one-way links alone.

## Reproduce

Run the following from this directory with Python 3.11 or later, assertions enabled, and SymPy 1.14. Tectonic is needed only for the PDF.

~~~sh
python3 -B verify.py > /tmp/prime-graph.log
diff -u checks.log /tmp/prime-graph.log
tectonic Prime-graph.tex
~~~

The bundle includes the PDF, source, checker and output. Exact symbolic identities and finite tests complement the proof. There is no Lean certification or claim of priority. Neither unrestricted finiteness nor nonexistence follows.
