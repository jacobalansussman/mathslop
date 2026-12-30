# Learning representations for the global incompatibility problem

Jacob Sussman · 30 December 2026 · AI-assisted research drafts and reproducible experiments

[Read the paper](Return-times.pdf) · [Proof in Markdown](RETURNS.md) · [LaTeX](Return-times.tex) · [Methods](METHOD.md) · [Run log](replay.log)

**Can many primes collectively supply exactly what they owe?** In a hypothetical odd perfect number every copy of every odd prime must come from someone's divisor sum. Follow a randomly chosen copy back to its supplier, and repeat. A path can split and rejoin other paths. The useful question here is when it first gets back to **any member of a chosen group**.

The main draft gives a restriction for **every group of primes at every positive time**, with no cutoff on the primes or exponents. The computational work explores how a learner can construct its own variables and states. The proof is an additional mathematical argument. The global incompatibility theorem remains open.

## The strongest proposed result

Choose a nonempty proper group $T$ of primes dividing $N$. Give prime $p$ weight $h_p=v_p(N)\log p$, and let $H$ be their total weight in $T$. Start in $T$ proportionally to those weights. From $p$ go to $q$ with probability $v_p(\sigma(q^{v_q(N)}))/v_p(N)$. Write $\tau_T$ for the first positive visit to the group.

For each proposed time $n\ge1$, **either** the whole graph splits into exactly $n$ cyclic classes, with $T$ one class, **or**
$$
 H\Pr(\tau_T\ne n)\ \ge\ \tfrac12\log(3/2).
$$

In the first case every path starting in $T$ returns to $T$ for the first time at step $n$, though individual paths can branch. If the graph has period $D$, the number of exceptional nonempty proper groups is exactly $\sum_{d\mid D,\ d\ge2}d$. The square-repunit argument restricts the singleton exceptions to at most two primes and gives $2D\le\omega(N)+2$.

The key change is to count a first visit once. Charging every visit would let the same error accumulate indefinitely. With first visits the total error budget is $\log 2$ across all times. An odd factor that crosses outside a prescribed layer carries at least $\log 3$ in the underlying factorization. [Sections 2–3 and 6](RETURNS.md) account for the probabilities that multiply those costs, including when the prime of odd exponent has already appeared.

**Limit.** The bound is absolute in logarithmic weight. Its probability version weakens as $H$ grows. Missing a scheduled return is compatible with staying inside the full graph forever. To reach global incompatibility one would still need to show that exact divisor sums force a violation of this restriction or rule out the remaining patterns by another argument. Even excluding all periodic partitions would leave aperiodic graphs.

## What the learner actually did

| Test | Outcome |
|---|---|
| Construct states and transition rules from return counts | Exact minimal rational linear representations on ten small networks built from genuine divisor sums. Three shrank, one from 8 vertices to 6 states and two from 10 to 8. |
| Make a learned quantity available to the next search | Recovered a weight, a way of propagating that weight, and a correction for an open system. A wider one-stage search also worked. |
| Transfer a rule to five more networks | 521 distinct count queries fell to 436, with 14 exact equivalence checks in both runs. Reusing all the old probes cost 627 queries. |
| Change the starting convention | Starting from the largest prime erased the gain. Both methods used 538 queries after the transferred rule was rejected. |

The useful rule here is simple. When the starting prime is the smallest, a nonempty return has to begin by going up and end by going down. The procedure learned that restriction from earlier models. The graphs overlap and were hand selected. They are local examples, with no odd perfect number assumed as training data. This establishes a limited ability to construct and reuse representations inside a supplied mathematical framework. The choice of representation families, the first-visit specification and the proofs came from the research process outside the learning code.

## Other results and controls

- [Squares](SQUARES.md) proposes $(Q^n)_{pp}\le3/4-2^{-n}$ for every $n\ge2$ on paths confined to exponent two. At three steps this changes the project bound from $7/8$ to $5/8$. The proof covers paths that rejoin.
- [Equal exponents](layers/README.md) and [mixed exponents](layers/RENEWAL.md) give separate estimates and the waiting-time argument for single primes.
- [Repeated factors](residual/README.md) counts distinct obstructions across cyclotomic layers. Its finiteness application uses previous draft estimates.
- [Sparse divisor graphs](circuits/README.md) gives a conditional rank argument assuming (F) and compares it with a concurrent project result.
- [Earlier report](earlier/OPN-Discovery-Report.pdf) and [earlier lab](earlier/OPN-Discovery-Lab.zip) preserve the preceding discovery and counting experiments. That archive has its own replay instructions.

The mathematical notes are drafts for independent review. No priority, Lean verification or proof of nonexistence is claimed.

## Reproduce

Use this directory or extract the accompanying Global-Incompatibility-Lab.zip. The archive contains this directory's files except the archive itself. With Python 3.12 and its standard library, run

~~~sh
python3 -B run.py
~~~

This rebuilds the six JSON records in memory, compares their exact serialized contents with the stored files, then runs the checks for the three companion notes. The optional flag --write regenerates the records on disk. The earlier lab is separate. The PDF can be rebuilt from Return-times.tex using two passes of pdfLaTeX with the listed TeX packages.
