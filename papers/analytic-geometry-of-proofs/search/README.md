# How can a learner find the right tests?

Reproduction materials for Note 2 of the Analytic Geometry of Proofs. The checks use only Python's standard library. They were run with CPython 3.12.16. The PDF source builds separately with Tectonic.

## Try the transcript

From this directory run

```sh
python3 -O replay.py ROOT LL LR RRR RLLR LRLR RLLLRR
```

The program repeats the search using stored goal answers. Each selected experiment must agree with the next recorded position set before the answer is returned. After 552 observations it predicts goal 0 for the seven supplied switches. The prediction can lie outside the radius-five training region.

The empty string names the root in JSON. A path such as LR means go left and then right. A word is a set of paths. All omitted sites are zero. The command line uses ROOT in place of the empty string.

## Regenerate the evidence

```sh
python3 -O reproduce.py
python3 -O replay.py
tectonic Discovery.tex
```

The first command rewrites results.json and transcript.json using the recorded seed. The second checks the search again and predicts the goal of the empty word. No correctness check relies on Python assertions.

| File | Role |
| --- | --- |
| [learner.py](learner.py) | Adaptive experiment selection, interpolation and prediction. The only target access is a callback returning the final two-bit goal. |
| [laboratory.py](laboratory.py) | Reference machines, optional perturbations, simulator and paired-state verifier. |
| [batches.py](batches.py) | Fixed Note 1 plan, small-family majority decoder and the broad-family bounded-round strategy. These controls know the family design. |
| [controls.py](controls.py) | Check the minimum change for the width-two example at heights 3 through 40. Toggle 180 independent coefficients one at a time at height eight. |
| [reproduce.py](reproduce.py) | Main experiment suite. Generates the two JSON files. |
| [replay.py](replay.py) | Replay all adaptive choices and evaluate another input without the simulator. |
| [transcript.json](transcript.json) | Height-eight case, reference parameters for auditing, pivots, counts and 552 ordered queries with responses. |
| [results.json](results.json) | Query counts, controls, large cases and batch sizes. The batch entries count newly asked distinct queries in each round. |
| [Discovery.tex](Discovery.tex) | Complete paper source. |

## What was checked

The orientation sweep varies all child orders at heights H through 2 and both choices of the hidden interaction. At heights 5 through 8 it repeats each case with one seeded choice of additional tables and an invertible output map. These are 960 paired-state checks across both suites, including 512 at height eight. Larger heights use one case each. The paired-state recursion carries all possible pairs on the same word. Equal root outputs prove agreement for every input to that specific machine. The counts through height eight also check the input cardinality.

For the fixed-list control the bottom two orientations are canonical and the additional forms vanish. Only words of weight five can distinguish the interaction pair. For heights 6 through 10 the script tries every address and both interaction bits against the exact single-batch decoder. A separate height-eight case checks every batch count from one to five with the varying tables. These two decoders solve different promise problems.

The learner assumes shared bilinear operations, one local choice per site and a width cap. Its failure to find full rank raises `Unresolved`. A lower true rank, an insufficient menu of outside tests or a query budget can all cause this. The code does not certify these assumptions from sparse observations. The checks are finite experiments and the paper gives the general arguments.
