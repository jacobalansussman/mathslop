# Recursive SAC for matroid tensors

[Paper](../../matroid-towers/research/section-curvature/Section-Curvature.pdf) · [LaTeX](../../matroid-towers/research/section-curvature/Section-Curvature.tex) · [Tests and scope](../../matroid-towers/research/section-curvature/) · [Earlier matroid work](../../matroid-towers/research/)

The [triangle paper](../README.md) keeps the ordered maps at the ends of a path until the closing operation. The [Ingleton application](../ingleton/) does this with conditional kernels. Here there are two distinct recursions. The first passes a quotient diagram down a word. The second compares two complexes when we cut the diagram into pieces. This is a finite-dimensional use of the method. It does not rely on an arithmetic comparison theorem for matroids.

## Preserve the input for the next quotient

A row requests $e$ and kills a hyperplane $H$ missing $e$. If $W_H$ contains all suffix columns under $H$, the next state consists of the images of each individual suffix column under $e$ modulo $W_H$. Two diagrams of equal dimension can give completely different ranks on the next request. The scalar dimension becomes the output at the end of the path.

## Compare both complexes before taking lengths

For forbidden columns $Z$ and $T=Z\cup\{x\}$, form the complexes $K_A=[\bigoplus_{y\in A} U_y\to W]$ for $A=Z,T$. At a cut by $X\subset W$, lower columns are intersections with $X$, upper columns are images in $W/X$. The image of the connecting map is

$$
I_A=\frac{X\cap \sum_{y\in A} U_y}{\sum_{y\in A}(X\cap U_y)}.
$$

The map $\phi:I_Z\to I_T$ measures what changes when the requested column is included. The score lost under the cut is $\ell(\operatorname{coker}\phi)-\ell(\ker\phi)$. These signed terms telescope over any finite tree of cuts. In the binary three-space check, 3,486 cuts increase the score, 5,208 reduce it and 56,842 leave it unchanged.

## A test for future applications

Find a distribution whose mean score has a unique maximizing normalized rank at one step. On a finite polytope with nonnegative scores, if that maximizer has constant score on the tests, a moment just above one still contracts after normalization. Check the finitely many other vertices and then use convexity. Iterate on the actual quotient states. Integrality at the last step converts the moment bound to a lower bound on the size of the needed pieces.

Allowing the decomposition to see the test can mask a loss. Compare the joint distribution of test and decomposition to the product of its marginals. For the three-point line every factor cut down to lines costs precisely $\log(3/2)$ nats to recover all requests. Keeping $k$ of $n$ factors together reduces the price to $(n-k)\log(3/2)$.

## Boundary of the result

The signed comparison describes exactly what a cut removes. The strong dimension bound uses the basis distribution, connectedness and a convexity argument. The arithmetic results alone do not supply the large realizable pieces required for a proof of [Question 5(c)](https://arxiv.org/pdf/2507.10709). The unrestricted implication remains open.
