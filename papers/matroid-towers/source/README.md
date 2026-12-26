# Fractional tensor towers, disk diagrams and folded representations

AI-generated research draft for independent review, 26 December 2026.

The paper is Matroid-Towers.pdf. Section 8 compares the original tensor hierarchy, the common-observation and common-lift ideas, and the actual proof dependencies. For a first technical read, focus on Proposition 2.2, Theorem 3.1, Proposition 3.2 and Theorem 5.2. Section 7 is a separate exact-versus-limit result.

Question numbers follow the October 2026 revision of [Bérczi et al.](https://arxiv.org/abs/2507.10709v2). The answers to 5(a) and 5(d) are proposed negative answers. The answer to 5(c) is affirmative for the stated sofic family. The paper leaves 5(b) and general 5(c) unresolved. No priority or formal verification claim is made.

## Reproduce the checks

Run in a fresh extraction of this directory with Python 3.9 or later and assertions enabled. Only the standard library is needed. The first and fourth commands regenerate the two supplied JSON files. The last two commands create example outputs in the current directory.

```sh
python3 witness.py
python3 finite_checks.py
python3 matrix_check.py
python3 disk_check.py
python3 word_family.py free.json ab --relations aa bb
python3 word_family.py trivial.json aa --relations aa bb
```

The combined expected stdout is in results.txt, generated with Python 3.9.6. To rebuild the paper, run the following twice in this directory with a standard LaTeX installation that includes Latin Modern, AMS packages, geometry, booktabs, xcolor and hyperref.

```sh
pdflatex -halt-on-error -jobname=Matroid-Towers Towers.tex
```

## What each test covers

- witness.py constructs the 388-point matroid and the words on its side edges. It checks line intersections, induced cycles, ordered products and all 2,055,375 possible choices of one edge per side. In matroid.json the point indices start at zero. Every pair absent from the listed long lines is an ordinary two-point line. The marked basis is the deliberately missing triangle.
- finite_checks.py verifies finite windows of the ray action, computes the grid defects by cycle orders in the regular action, checks cube generation and clique branch sets, and tests propagation on an octahedral disk. The factorial-size matrices are never materialized.
- matrix_check.py checks same-side pairs and every edge transversal at width three over the field with 2,147,483,647 elements. It uses exact monomial products and checks selected ranks independently by elimination. Its one exceptional triple (106, 173, 377) should lie on a line. It is different from the deliberately missing triangle. The four-element field check concerns only the eight word differences.
- disk_check.py produces a separate small example on 15 points. The file disk_inequality.json includes a spanning tree, dual order, attachment forest and coefficients for Proposition 3.2. Sum each coefficient times its subset rank. The result should be nonnegative on a compatible polymatroid and is −1 on the example. All 384 tree choices at a fixed attachment forest are tested on the example and 128 sampled binary subspace arrangements.
- word_family.py implements the one-word construction. Each lowercase ASCII letter is a generator and uppercase means inverse. Use up to 25 distinct letters to leave one free for the commutator. The two examples present the free product of two cyclic groups of order two. Their marked words before taking commutators are ab and aa. The first survives and the second is trivial. The program generates incidence data and does not decide the general word problem.

## Independent review checklist

1. Check that the graphic rank formula holds for every base subset at once, including after contracting full columns.
2. Check that disk vertices with repeated images remain distinct and that transferring an edge charges its conditional rank exactly once. Trace both the boundary and interior edges in the dual order.
3. Verify the cyclic orientation of the missing triangle and the use of commutators to obtain infinite order in the free product. Check additivity on closed invariant spans in the infinite module.
4. Check the quantifiers in Corollary 5.3. A new bad example can depend on the two prescribed computable functions. No single failed example has arbitrarily accurate models.
5. Check the elementary abelian subgroup bound in arbitrary characteristic, the conjugation induction and the wrap errors in the ray construction. Compare recent characteristic-set papers for overlap.
6. The finite tests leave the unbounded arguments to mathematical review. The package contains no Lean formalization or independent referee report.

