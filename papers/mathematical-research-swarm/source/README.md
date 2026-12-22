# A mathematical research swarm

A companion to the ten-page MathSlop note for Jacob A. Sussman, 22 December 2026.
This archive contains an executable **small-state scheduling model**, an experiment on learned scheduling and a protocol for using actual research workers. There are no API calls, external jobs, secrets or language-model workers in the programs. The scheduling estimates are conditional on supplied probabilities. No probability here certifies a mathematical assertion.

## One-minute example

Extract the archive. From the directory containing this file, run with Python 3.10 or newer.

```sh
python3 plan.py example.json
python3 planner.py
```

The first command recommends two independent attempts at piece 24. The forecast of completion under that plan is 3/4. The alternative requiring both 14 and 23 succeeds with probability 1/4 if one worker tries each. Repeating an identical deterministic call would violate independence.

The JSON input uses the following conventions.

| Key | Meaning |
| --- | --- |
| rates | Named artifacts and independent per-attempt probabilities, preferably rational strings |
| routes | A list of sufficient sets. A route needs every member. Any one complete route suffices. Shared IDs refer to precisely the same reusable object, including context. |
| known | Names of acquired artifacts already checked against their contracts |
| waves | Sizes of remaining simultaneous batches in chronological order. All outcomes arrive at each boundary. |

Update known and remove the first wave after observations, then replan. Only one optimum is displayed. A forecast of zero may mean the deadline is too near. An empty family has no proposed route. A family containing an empty set has a satisfied route. Both statements concern only your supplied graph.

Every listed artifact is always available to attempt at unit cost. Attempts can be repeated, commute and have fixed independent success rates. Successful results remain available. Generation of new routes, conditional tasks, failed joins, correlated outcomes and uncertain rates need more state than this demo supplies. If witnesses differ across two routes, use separate IDs and an explicit bridge, or mark the route inadmissible. Do not treat a conjectural bridge as already proved. Exact enumeration is exponential. Use small local graphs.

## Reproduce the checks

The second command above recomputes the exact arithmetic in exact.json. Python assertions must be enabled. It enumerates all 64 histories, distinguishes 55 different completion profiles, checks a second dynamic program for two-worker batches, and compares all 1,287 fixed schedules up to order. Its four-color target is a new finite exercise using the balanced halves from [Representation Note 8](https://github.com/jacobalansussman/mathslop/tree/main/papers/geometry-of-representations/transport). It does not compute the asymptotic storage rate from that paper.

The following additional commands assume Python 3.12.16. The first one installs the recorded package versions in an environment of your choice. The last one takes a few minutes on a CPU. It overwrites the local router-results.json with the results for that run.

```sh
python3 -m pip install -r requirements.txt
python3 audit.py
python3 router.py
```

- audit.py uses the supplied held-out configurations. It checks 48 transformations of the simultaneous action on rates, histories and batches on one heterogeneous instance, a collision after erasing the pairing, the untrained route rule and rational arithmetic from pages 8–9. It does not prove the analytic arguments. Compare to audit-results.json.
- router.py uses dynamic programming to label all legal state and action combinations in each training environment, including states that may not be reached at a particular horizon. A state is a subset of the six pieces. There are 21 possible unordered two-attempt batches with repetition before filtering. The model never picks an already acquired piece on a nonterminal state. All transition sums use double precision. Three held-out optima are compared against the independent rational planner.
- A split fixed by seed 20261222 holds out 55 entire orbits from 220. Artifacts are interchangeable only under permutations preserving the three complementary pairs and moving success rates with them. The 275,220 training rows are dependent observations, not independent sample units. The graph structure itself is shared across the split.
- The two models use the same 19 numerical inputs before ordering, architecture, training examples, labels, optimizer and three seeds. Features differ by canonicalization. The ordering retains pair boundaries in one case and removes them in the other. Output is a regression score for a proposed action. Its target is five times the signed difference between the optimal continuation value after that action and the best available value. The controller takes the largest score. Ties within 1e-11 are averaged uniformly.
- Training uses up to 60 epochs. All six original runs reached the cap and produced the expected scikit-learn convergence warnings. The experiment reports those fixed-budget fits without claiming convergence. Numerical details can depend on the machine and software. The recorded seed scores and held-out rates are in router-results.json. Retraining does not require downloading pretrained weights.
- The extra hand-written rule in audit.py scores each action using its expected best remaining route product after this round. It is an additional comparator, not an optimized policy. It does not model the remaining time. No general benchmark or statistical significance claim follows from this example.

## The note and the pilot

Read Protocol.md for worker instructions, acceptance tests and a proposed first MathSlop pilot. The primary source materials are [the project goal](https://github.com/jacobalansussman/mathslop/blob/main/RESEARCH-GOAL.md), [Learning Note 1](https://github.com/jacobalansussman/mathslop/tree/geometry-of-learning/papers/geometry-of-learning), and [the ATG series](https://github.com/jacobalansussman/mathslop/tree/main/papers/recursive-atg).

To rebuild the PDF, install the packages above and provide static Lato-Regular.ttf, Lato-Bold.ttf, Lato-Italic.ttf, Lora-Regular.ttf, Lora-Bold.ttf and DMMono-Regular.ttf in a fonts subdirectory. The families are available from Google Fonts. Then run `python3 note.py`. Matplotlib supplies the mathematical glyphs. The note uses the recorded outputs for its chart and prose that describes the original run. The renderer prints each page's content extent for layout inspection.
