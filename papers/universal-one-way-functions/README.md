# Symmetry in a universal one-way function

**Research draft · 22 December 2026**  
[Read the paper](Symmetry-and-universality.pdf) · [Reproduce the checks](source/) · [Source ZIP](Symmetry-and-universality-checks.zip) · [Recorded results](source/results.json)

Can we save work in a universal one-way function by grouping equivalent programs before we run them? This note studies a clocked interpreter with fresh random inputs. It combines recursive state refinement, permutation symmetry and moments of independent copies.

## What worked

- **An exact local saving.** At a four-bit read with four possible successor states, 4,294,967,296 labelled assignments reduce to 969 histograms. A reversible change of random coordinates accounts for adaptive reads and loops.
- **A forward construction.** A prefix code budgets independent input blocks for a growing list of representatives. The conditional, asymptotic universality proof uses standard closure properties. Simulated ticks total at most the input length. The streaming algorithm has a linear word-RAM bound.
- **A limit on global grouping.** For each power of two r at least two, fewer than 12r states suffice to realize r^r different sorted output probability lists. Even arbitrary input and output permutations leave them distinct. The distinction survives tensoring with a common independent distribution.
- **A limit on low-order tests.** Even when all moments up to order A agree, for A growing more slowly than the square root of r a class can still contain r^((1−o(1))r) distinct lists. The paper includes an exact example that first differs at order four.

## Where the approach stops

The proof relativizes. It leaves [Trevisan’s question](https://eccc.weizmann.ac.il/report/2010/034/) open, and the enumeration still reaches only two-state programs at 2^28 input bits in the tested ordering. The counting result covers methods that preserve all output laws up to relabelling. It does not rule out a different universal construction.

These are AI-assisted mathematical arguments for review. No novelty or deployment claim is made. The code is a forward model for reproducing the mathematics. Do not use it to protect data.
