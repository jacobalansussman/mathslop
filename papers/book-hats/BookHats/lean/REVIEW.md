# Review guide

## The game

Begin with `Book.proper_book` in `Book/Verified.lean`. Its only explicit inputs are a natural number k and a proof that k ≥ 3. The existential threshold depends on k. The impossibility of a larger palette is quantified over all page counts, including those below the threshold.

A row is a function from a finite index type to natural numbers. Legal spine rows are injective with entries below q. Page colors are below q and different from every spine color. Different pages may agree. A page sees the entire spine row. Each spine sees the page row and the spine row with its own position masked by zero. Its index is part of its view. The strategies are chosen before the coloring, and one correct guess suffices.

Both strategy outputs in `PaletteWins` have type `Fin q`. For positive q, `palette_iff` proves equivalence with the natural-number formulation `Wins` by reducing guesses modulo q, preserving every correct guess. The audit checks the first five eventual values, 42, 305, 3439, 50106 and 873662, by specializing the general theorem.

## The three inputs

All declarations in the table have prefix `Book.Iso.`. Dimension d in the interpolation and strictness rows is the dimension of a slice, one less than the number of spines.

| Input | Principal declarations | Proof in Book/ |
| --- | --- | --- |
| Projection bound and first deficient cardinality, d ≥ 1 | `projection`, `minimum`, `ordinary` | Boxes, Exchange, Fill, Stack, Transpose, Threshold |
| Interpolation for all admissible sizes, d ≥ 6 | `frame`, `uniform` | Scalars, Polygon, Majorant, Uniform |
| Uniqueness of the admissible small slice at equality, d ≥ 2 | `sharp`, `strict`, `nested` | Strict, Exact |

1. The balanced-box recurrence defines a numerical function. The stack inequality bounds its value at a total size by the cap on individual sizes plus their lower-dimensional costs. Slicing proves the projection lower bound for arbitrary families. A ratio comparison at closed sizes and the face recurrence rule out deficiency below M(d).
2. The proof constructs the interpolating function from affine lines and verifies the needed comparisons and scalar inequalities. The general deletion argument then applies in every dimension k ≥ 7.
3. A transfer between two incomplete layers cannot increase the sum of projection costs. For the last transfer, the gap between costs reduces to a strict inequality one dimension lower. The induction ends with a planar inequality. This forces the small slice to have precisely M(d) points. The proof recovers the remaining cube by counting and recursively classifies the layer.

The finite cases are also kernel proofs. The three-spine argument uses planar bounds in Three and SharpThree. FourLines and Four supply affine certificates for four spines. Peaks and Middle use the face recurrence on intervals for five and six. The sufficient upper bounds 329 and 3456 are deliberately looser than the enumerated maxima 321 and 3450. No external certificate file or native compilation is needed. Some earlier auxiliary lemmas still take hypothesis structures. In Verified, `complete_inputs` constructs the required data from proved results.

## The obstruction objective

The Lean name `cost P` denotes the projection sum L(P). The minimized quantity in the paper is the number of rows plus the size of their combined support. A family is deficient when `bad P` holds, meaning L(P) is strictly smaller than the number of rows. Properness requires distinct entries in each row.

All entries below are in namespace `Book`.

| Declaration | What to check |
| --- | --- |
| `construction`, `upper` | A proper deficient example meets the required bound and defeats any larger palette. |
| `obstruction_lower` | Every proper deficient family has objective at least C(k). Together with the construction, this justifies the definition of `Optimal` by objective at most C(k). |
| `book_sizes` | Every optimum has exactly M(k) rows using exactly k² labels. |
| `book_shape` | Both directions of `Optimal P ↔ Pattern P` hold. |
| `book_nested`, `Iso.nested` | Recursion holds for optimal proper families and also for ordinary deficient families of size M(k). |
| `book_no_box` | An optimum cannot equal the full product of its coordinate alphabets. |

In `Pattern`, removing one entire slice leaves a proper full cube. Properness of that product forces disjoint alphabets. The removed label occurs in the cube and is absent from the projected layer. Equality of the deleted-coordinate views means that the layer projects into the cube face. The layer has M(k−1) points and is deficient. The recursive decomposition is spelled out by `Nested`.

## Check the proof environment

The audit prints definitions, statements and dependencies. The replay driver imports the compiled library to collect its declarations, builds a fresh environment from only external dependencies, rejects project axioms among the safe total declarations and invokes `Lean.Environment.replay`. It compares all collected types and checks nine named theorem entries. The recorded run includes 38 project modules, 1,634 safe total declarations and 8 excluded unsafe or partial implementation entries. The excluded entries are outside the proof replay. The axiom lists of the headline results contain no placeholder, compiler-trust or project axioms.

The paper gives conventional mathematical arguments. Appendix B explains where the formal proofs take different routes. The kernel checks the Lean statements. A reviewer still needs to assess the translation of the problem and the prose.
