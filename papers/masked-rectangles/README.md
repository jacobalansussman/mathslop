# Masked rectangles for recursive integer multiplication

[Read the paper](Masked-rectangles.pdf) · [Download the checks and source](Masked-rectangles-checks.zip) · [Browse the source](source/)

**Follow-up** · [Carrying mixed labels through a swap circuit](carried/Carrying-mixed-labels.pdf) · [Source and checks ZIP](carried/Carrying-mixed-labels-checks.zip) · [Browse the follow-up](carried/)

The follow-up carries a coded correction through several stages and tests what still forces full-size transfers. [CrocSwap PR #8141](https://github.com/CrocSwap/integer-mult-bounds/pull/8141) contains the research submission.

Can a multitape machine multiply two $n$-bit integers in $O(n\sqrt{\log n})$ time? This draft asks how much of the overhead comes from choosing a separate first differing bit in every position. Joint binary tests can cover many positions at once. The groups overlap, so only the first successful test is allowed to deliver each pair.

**Status** — AI-assisted research draft, 21 December 2026. The proposed asymptotic improvement depends on the tape, Walsh and rounding assumptions on page 2. The lower bound concerns a restricted model of address preparation. The square-root endpoint remains open. No independent review, formal verification of these arguments or priority claim is implied.

## Reading guide

| Pages | Topic |
| --- | --- |
| 1–2 | Candidate overhead estimate and inherited assumptions |
| 3–6 | Joint tests, crossed anchors, masked transfers and spatial recursion |
| 7–9 | Walsh recursion, numerical error and conditional transfer to multiplication |
| 10–14 | Lower bounds for separately stored labels, including persistent layouts |
| 15–16 | Exact checks, references and review guide |

## Reproduce

From [source/](source/), run the following with Python 3.10 or later.

```sh
python3 -I -B check.py > replay.json
cmp replay.json results.json
```

The [reproduction guide](source/README.md) covers the second run with optimization, the deliberate duplicate-counting control and the optional PDF build. The finite checks cover algebraic identities and examples. They do not simulate a complete tape machine.

## Related work

This note builds on the [numerical tape overhead construction](https://github.com/CrocSwap/integer-mult-bounds/pull/8103) and the questions about [joint covers](https://github.com/CrocSwap/integer-mult-bounds/pull/8120) and [shared preparations](https://github.com/CrocSwap/integer-mult-bounds/pull/8128). See the [source pins](source/sources.json) and the references on page 16.
