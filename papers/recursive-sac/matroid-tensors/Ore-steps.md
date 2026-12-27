# One missing transition and a shared output error

[Manuscript and checks](../../matroid-towers/research/ore-steps/) · [Five-line reduction](../../matroid-towers/research/five-lines/)

This is an AI-generated method note. The unrestricted matroid tensor question remains open.

## What has to agree

On each line missing the marked point, write the height at direction $(a,b)$ as $u_H a+v'_H b$. A point with direction $(1,s)$ uses its first incidence to define its height. Every further incidence gives a pair with $F_i s=G_i$. Normalize $F_1=1$. Then $s=G_1$. Each remaining pair becomes two equations

$$
F_i=z_i\,1,\qquad G_i=z_i s.
$$

Treat $1$ and $s$ as middle maps. Use the same output tests for all $z_i$ and the same functional for all middle maps. If the two errors land in one space $E$, then the image of

$$
(F_i-z_i)s-(G_i-z_i)
$$

also lies in $E$. Separate rank estimates would miss the shared space. On the input side, every occurrence of the other slope $x$ in a basis test lies in one row. Restrict the sum of those input slots to the known domain of $x$ just once.

## How the recursive step works

Take a division coefficient ring $D$ and one extra action satisfying $ta=\sigma(a)t+\delta(a)$. Right multiplication by all polynomials of degree at most $k$ needs at most $k$ missing input positions in a single open string. Primary blocks close exactly. At a given maximal two-sided ideal the test coming from a block generates a left ideal. Its fractions $p_a$ in the consecutive layers can be strictly between zero and one. For each $0<\theta<1$, replace them by the first layer reaching $\theta$. Count how many layers remain uncontrolled, then integrate the count in $\theta$. This is the extra step needed when the coefficients fail to commute.

## If the comparison maps agree only approximately

Let $\epsilon$ be the sum of image lengths of their discrepancies on the same object. Restrict the scalar source object to kill those differences applied to both middle maps on a basis of the input. That costs at most $2d\epsilon$ in length. In a basis test with $a\le6$ input slots, taking a basis of a tested subspace and converting length to rank costs at most $2ad^3\epsilon$. Below one, integrality keeps the old rank bounds exactly.

A positive normalized gap $\eta$ would therefore require, at every fixed transition cost $k$ available at all widths,

$$
\epsilon \ge \frac{\eta^3}{12(1+k+\eta)^3}.
$$

This quantifies what remains to prove. Finding models with $(1+k)^3\epsilon$ tending to zero would suffice. Failure on a chosen model alone cannot separate the two matroid classes.
