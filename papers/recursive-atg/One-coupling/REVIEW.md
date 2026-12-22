# Review brief for a second agent

The aim is to detect any discrepancy between the published question, the paper and the machine-checked statement. Please give separate verdicts on statement fidelity, kernel verification, exposition and priority. Report concrete paths, theorem names, versions and command outcomes. Record any new hypotheses or failures precisely. A compile failure caused by missing dependencies should be identified separately from a rejected proof term.

## 1. Check the proposition before seeing the proof

Start with [the source article](https://arxiv.org/pdf/0901.0055v3#page=17), Theorem 3.6 and Conjecture 3.8. Read the surrounding definitions and write a fresh statement using standard Mathlib notation. Then compare it against Statement.lean and try to prove your statement by exact application or elementary rearrangement of EntropyCover.conjecture38.

- The group is arbitrary abelian and can have torsion. Finiteness applies to the summand family and its sets. The DecidableEq instances permit finset operations and can be supplied classically.
- The starting set and each summand are nonempty. Empty A makes the ratio undefined. If a summand is empty the left sumset is empty and the case is immediate with zero-weight factors omitted. The formal statement treats nonempty sets.
- There is no upper bound on the real weights and no integrality condition. Coverage at each index is at least one. A specified family can omit arbitrary subsets. The empty sum is the singleton containing zero under Pointwise addition.
- The left side uses a nonempty subset Y of A in both numerator and denominator. Every right-hand ratio uses the original A. In the public theorem the denominator casts and exponents are real. The coefficient is exactly one.
- The preceding article theorem uses an auxiliary set D. The conjecture is about the complete sum of the increments. No arbitrary restriction of that terminal sum is being asserted.

## 2. Rebuild from source

Check SHA256SUMS, inspect the scripts, run the reproduction procedure and retain stdout, stderr and exit status. For a separate check, use Lake to build the library and then run the following from the project root after the dependencies are present.

~~~sh
lake build EntropyCover
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Statement.olean Statement.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Compare.olean Compare.lean
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v EntropyCover Statement Compare
~~~

Look for proof placeholders, extra axioms, changed definitions, evaluation shortcuts, foreign code or nonstandard elaborator extensions. Expected dependencies for the comparison theorem and five results in Audit.lean are exactly propext, Classical.choice and Quot.sound. The source preflight is a convenience scan. Lean's axiom report and kernel replay carry the mathematical check. Leanchecker uses Lean's own kernel and is not an independent implementation.

## 3. Inspect the general argument

- **Distribution model.** Law p asserts nonnegativity and total mass one. The observation mass at x is the sum over all y with the same observed value. Equality of the resulting functions is equality of finite marginal laws since the sample space is fixed. The entropy convention is the negative expectation of log mass. Real.log at zero creates no nonzero contribution.
- **Recombination.** The proof fixes separate input laws and the terminal law. The initial coupling of the two endpoints may change. The two blocks in the formal proof are the prefix and the pair of partial sum and remaining increments. The Rectangle predicate expresses uniqueness of a path given compatible blocks and existence for any two blocks sharing the partial sum. Check the zero-mass case in glue_marginal.
- **All cuts.** A single maximizer handles an arbitrary cut. The formal proof derives the needed entropy equalities using strong subadditivity. Look at cut_bound, diamond, factors and simultaneous_law. The four-corner argument only requires that any triple of sums recover the fourth sum.
- **Fractional cover.** The intermediate entropy increments can have either sign. The majorant is monotone. The positive part is bounded by applying the chain estimate on the positive coordinates alone. Check that Covers permits excess mass at each index.
- **Matching.** The formal injection lands in G times a finite set of copies. The edge condition ensures its reachable labels are in A plus the total sumset. The minimum ratio is obtained by exhaustive minimization over finite subsets as a mathematical existence statement. There is no computational bound on the group or source size.

## 4. Check prior work separately

The recombination argument builds directly on [Nair, Namayandeh and Zhu, Theorem 2.1](https://arxiv.org/abs/2610.11614). Compare their actual statement and proof with the simultaneous coupling in this draft. In particular, search for an earlier proof for arbitrary overlapping fractional covers and for a general coupling statement implying it. Formal verification alone cannot settle priority.

A useful report includes your independently written proposition, the proof matching it to the checked theorem, an axiom list, the replay exit code, and any discrepancies with the paper.
