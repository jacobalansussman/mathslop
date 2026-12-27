# How an exact boundary condition can miss finite approximations

[Paper and checks](../../matroid-towers/research/expansion/) · [Earlier program](Cyclic-program.md) · [Research index](../../matroid-towers/research/)

Research note for independent review. The original matroid question remains open in this work.

## Which implication fails

A proposed recursive strategy chooses a direction at a point, normalizes the transitions between incident lines and searches in an exact representation for a large coefficient space with small relative boundary. A subspace on which each transition can be followed except in $o(d)$ dimensions would have

$$
\max_i \dim(V+z_iV)-\dim V=o(d),\qquad d=\dim V .
$$

The accompanying draft constructs a matroid with finite approximations over $\mathbb F_2$ for which every direction through the marked point and every exact representation satisfy

$$
\max_i\bigl(\dim(V+z_iV)-\dim V\bigr)\ge d/36{,}503{,}040 .
$$

This includes varying the division ring, the realization, the references and the pivot. It rules out necessity of the small-boundary condition. Its uses as a sufficient condition are intact.

## Why the information survives changing directions

1. Put the expanding site equations on fourteen decoded operators alongside two data operators for the original instance. They admit joint ranked realizations by amplifying a solution of the data equations and taking a rank limit of finite site arrays.
2. Use polynomial expressions symmetric in the two program letters. Commutators with polynomials in their sum change sign under exchange even on an arbitrary realization. Even products of these factors remove the sign. The initial register test therefore propagates around the entire program without paying its length in the boundary estimate.
3. Expose two heights $b,c$ at one ordinary point. They give the pair $cb^{-1},b^{-1}c$. Signed equations provide copies in the other directions. On the least direct of the five lines, subtracting opposite edges along a fixed part of an additive cycle cancels all the private pads.
4. Each change of reference becomes a difference of two comparisons. Division by a common recovered unit leaves only simultaneous conjugation, which preserves the polynomial equations.

## What a further step must allow

The site equations close on finite arrays up to a sector of vanishing relative dimension. That error is essential. Any argument with approximate transitions should account for where the equation errors occur before passing to an exact limit. Section 5 of the paper gives the residual-rank criterion on the exposed pair. The same criterion still contains arbitrary input systems, so the reduction alone yields no separation.
