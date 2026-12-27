# Restoring a coordinate with one common map

[Five-Lines.pdf](../../matroid-towers/research/five-lines/Five-Lines.pdf) · [LaTeX and tests](../../matroid-towers/research/five-lines/) · [Earlier method note](https://github.com/jacobalansussman/mathslop/tree/main/papers/recursive-sac/matroid-tensors)

The earlier recursive SAC calculation compared the two maps across a cut. Here the cut is projection along one matroid point $p$. We need a single choice of the discarded height coordinate for every subset. The method asks which relations must survive that choice. The argument uses linear algebra over division rings and does not assume any transfer of an arithmetic theorem.

## Keep the kernels in the same ambient space

After projection, take each kernel $D_A$ of the sum of the columns in $A$ and extend it by zero to the common direct sum of the input spaces. If a hyperplane $H$ misses $p$, its relations must remain relations after the lift. Every admissible height must kill

$$L=\sum_{H\not\ni p}D_H.$$

A basis $B$ avoiding $p$ instead needs the height to be injective on $D_B$. Thus the forced loss is the kernel dimension of the composite

$$D_B\longrightarrow W\longrightarrow W/L.$$

Summing the dimensions of the separate relations discards how they overlap. Passing to this quotient preserves the overlap for all the basis tests at once.

## Why a single choice works

At width $k$ in rank three, each such basis has a projected relation space of dimension $k$. Its image in the quotient has dimension at most $k$. One map from the quotient to a space of dimension $k$ can be injective on every one of these images, after extending the center if necessary. Along a pencil of maps only finitely many central scalars can destroy a chosen full minor. This realizes the optimum deficiency for all bases simultaneously. Approximate representations can be normalized back to the exact five directions at vanishing relative rank cost. See Proposition 2.5.

With commuting projected operators, take a vector with maximal annihilator and pass to fractions of the corresponding domain. Clear a common denominator before applying the original height maps to a putative intersection. There is no need for those maps themselves to extend to the fraction field. This proves the four-line result.

## What changes at five lines

The non-Pappus check gives $\dim(D_{789}\cap L)=k-\operatorname{rank}(TS-ST)$, where $T,S$ are the two free directions. Scalar directions over a field force full loss there. A concrete width-two pair restores all 51 bases missing the chosen point. This is why keeping multiplication order matters.

For the general five-line family, one still has to find directions making the largest relative intersection arbitrarily small, or prove a positive lower bound for a particular tensor-compatible example. Neither the common-map argument nor its successful nine-point test guarantees such directions. The draft awaits independent review.
