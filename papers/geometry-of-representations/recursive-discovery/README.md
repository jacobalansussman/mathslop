# Can a search procedure learn to invent better rules?

**Jacob Sussman · AI-assisted research experiment · 30 December 2026**

[Research goal](../../../RESEARCH-GOAL.md) · [Experimental design](PROTOCOL.md) · [Exact arguments](COLLISIONS.md) · [Proof search](tactics/) · [All records](results/)

One BookHats puzzle has two choices that look identical under every one of our original twelve measurements. The assignment `01110` works. The assignment `01101` assigns two jobs to the same vertex. A search over formulas using only those measurements could run forever and still give these choices the same score.

We gave the learner observations of short paths and let it choose how to summarize them. It found a rule that separates all 9,356 assignments correctly with a zero threshold. We can also explain why the rule works on larger graphs. This was the clearest improvement from changing what the learner could see.

**The evidence for recursive improvement is mixed.** Letting a search controller propose its own replacements gave small gains or losses. A later method that remembers successful fragments and avoids repeating old choices did better on a new graph test. Most of the techniques here are bounded program search, statistical reuse and constraint propagation. We make no priority claim.

## Try it

Use Python 3.12 and NumPy. No model weights, network calls or GPU are needed for the experiments. Run the following from this directory.

```sh
python3 -m pip install -r requirements.txt
python3 demo.py
python3 demo.py noisy-w
python3 demo.py extended
python3 scorecard.py
python3 tactics/fallback.py suggest '2 ≤ ↑d_max'
```

To save a search history and continue it, use distinct checkpoint names.

```sh
python3 memory.py learn book-hats --rounds 1 --save local/first.json
python3 memory.py learn book-hats --resume local/first.json --rounds 2 --save local/third.json
```

Each round adds 16 previously untested programs to the archive. The example shows a fresh proposal and its development score. That score can go down. The finite vocabulary has 500 entries. No background service runs between commands.

## 1. Does feedback help discover new rules?

In the last experiment we froze 14 proposed rules and a chosen winner for each run **before** testing them on 24 larger graphs. Each graph has ten edges. The original collection has at most nine. These are new connected bipartite graphs with five vertices per side, generated for the same assignment problem. They are outside the original book construction. Only 48 of their 24,576 possible assignments are valid.

| How the archive grew | Found a rule beating all original single features | Found a perfect rule | Chosen rule’s mean first-choice success |
|---|---:|---:|---:|
| Uniform final sampling | 37/80 | 25/80 | 34.62% |
| Random collection, learned final sampler | 52/80 | 34/80 | 46.57% |
| Feedback during collection and final sampling | **60/80** | **43/80** | **57.69%** |

A perfect rule ranks only valid assignments at the top on every one of the 24 graphs. The perfect-rule count is a descriptive extra statistic. The best signed original feature scores just 2.15% on these graphs, so beating that baseline alone is a low bar. The archive experiment deliberately excludes familiar choices to measure invention. For solving these graphs directly, the earlier BookHats path rule already gives 100%.

The feedback and random-collection methods each sampled 48 distinct training programs, then had 14 attempts. Each archive estimates the value of fragments such as a reduction in a particular position or a pair of reductions used together. In the feedback arm those estimates guide the next collection round. All arms exclude the union of the two archives and block duplicate top choices on the fitting cases. Uniform final sampling ignores fragment scores.

The 80 runs share the 24 test graphs and come from five partitions, four training seeds and four final seeds. On the discovery measure the feedback arm beat random collection in six of 20 paired training groups, tied in 13 and lost in one. The first partition favored random collection. These results justify testing the method on new projects. They give no guarantee of ongoing improvement.

[Study details](METHOD.md) · [Frozen choices](results/unseen-rules.json) · [Larger graph scores](results/unseen-scores.json)

## 2. What changed in the mathematical representation?

**BookHats.** Under uniform tie breaking the original measurements impose an exact 86.90% ceiling on first-choice success across the 78 original tasks. The most frequent signed winner of the recursive runs, seen in just three of 80 runs, uses a path's position and arrow direction. A retrospective exact check found 78/78 first choices valid. The derived zero threshold classifies all 1,189 valid and 8,167 invalid actions correctly. We supplied the path observations. The learner chose reductions. The proof and threshold interpretation came afterwards. [Proof and examples](COLLISIONS.md)

**Noisy W.** A partial assignment must admit a single consistent completion. We supplied a small language for updating sets of possible values. Fitting kept any value with at least one live partner at every neighboring constraint. Repeating the update left 238, 28 and then 18 false positives on 12,710 training actions, with zero false negatives. A fourth update made no further progress on that metric.

After inspecting those failures we added a way to temporarily fix one value and run the update again. The learner selected two extra passes per tested value and required at least one surviving value at each position. This resembles singleton consistency testing. It never enumerates the joint solution in the learned filter.

| Check | Actions | Incorrect decisions |
|---|---:|---:|
| Three-copy training set | 12,710 | 0 |
| Four-copy transfer, frozen filter | 7,610 | 0 |
| Additional three-copy cases including impossible targets, reduced by symmetry | 853,504 | 0 |

The larger set has 119 mixed tasks with four distinct observed neighborhoods. The simpler two-pass filter already gets every decision right there. This test cannot establish the value of the extra step. The broader three-copy check does separate the methods, with 1,170 false positives for three base passes alone. These are finite decisions about fixed support tables. The general noisy W threshold remains outside the experiment.

[Four-copy design](EXTENDED.md) · [Learned updates](results/filter.json) · [Additional test](results/lift.json) · [Transfer records](results/evaluation.json) · [Stress test](results/stress.json)

## 3. Did recursive controller changes help?

The first experiment let a controller choose a new way to summarize its own search history. Both trained methods had equal numbers of labeled formula trials. The fixed proposer retained learned controllers and kept proposing changes at random.

| Mean first-choice success | BookHats | Noisy W | Four-copy transfer |
|---|---:|---:|---:|
| Search over the original summaries | 65.35% | 84.67% | 87.80% |
| Random proposals with structural inputs | 82.31% | 87.45% | **90.09%** |
| Trained controller with fixed proposer | 78.46% | 86.07% | 89.11% |
| Controller proposing its own successors | 80.61% | 85.74% | 88.60% |
| Check all 500 individual structural programs | **96.00%** | **96.14%** | **98.74%** |

The final row spends 500 trials per fit, compared with 14 at deployment for the other rows. Training and feature compilation have separate costs. For this small vocabulary the exhaustive sweep is a serious practical option. The learned filter above has a different hypothesis space and training procedure.

## 4. Does this help with Lean?

A separate rule learned from BookHats failures picked a backup tactic after `grind`. On 213 odd perfect number proof sites it recovered 110 sites versus 96 with the source-selected fixed backup and 109 with a simple one-token model. Both the learned and fixed backup recovered 18 of 58 full theorem sites. The gain over the fixed backup came entirely from local steps. Persistent feedback recovered one more theorem in replay and sometimes hurt local steps.

These are offline evaluations of 10,388 earlier Lean attempts, including failures. The release contains the recorded outcomes, the original probe, a recollection procedure and a notebook for new verified attempts. No new Lean compilation or open-problem result is claimed. [Tactic study](tactics/)

## Reproduce

```sh
python3 -m unittest -v
sh reproduce.sh
```

The full script regenerates the studies under `local/` and compares every published result byte for byte. Python 3.12.16 and NumPy 2.3.5 were used. Set `JOBS=1` to limit multiprocessing. The Lean study uses recorded outcomes by default. [Input provenance](finite/) · [Design and costs](METHOD.md) · [Original research snapshot](https://github.com/jacobalansussman/mathslop/tree/6a828dfe2e2e74ac70c5ae5bb6412553767d1599)
