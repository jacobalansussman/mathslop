# The Cost of Carrying a Choice

[Note 8](../Transport.pdf) · [Series](../README.md) · [Research goal](../../../RESEARCH-GOAL.md)

This research draft studies the normalized two-switch model of [Note 6](../Two-switches.pdf). A sender knows an entire block of legal traces. The receiver sees a color, a first binary switch, a second binary switch and another color in succession. The last color must differ from the first after applying the switch permutation. The three packets have 0, 1 and 1 bits per trace. The rate counts peak saved bits per trace in the limit of zero-error block coding.

## Findings

For four colors and a permutation that exchanges just two colors when both switches fire, the draft proves

$$
\log_2 3 + 0.0000115 < R < 1.629394693.
$$

This raises the lower margin in [Note 7](../Adjacent-states.pdf) from 0.0000015 to 0.0000115 bits and reduces the upper endpoint from about 1.656289 to below 1.629395. The true optimum remains open. Three quantities have different meanings.

| Quantity | Value for the single swap | Meaning |
| --- | ---: | --- |
| Orbit obstruction $\Lambda$ | $1/6$ bit | A relative entropy minimum over the covered pairs. It detects whether the baseline is attainable. |
| Actual excess $R-\log_2 3$ | Between 0.0000115 and 0.044433 bits | The storage cost above the correlated one-copy lower bound. |
| Eight-label budget $U(\pi)$ | Between 1.629394692 and 1.629394693 bits | A certified upper bound on $R$ from one particular construction. Its precision concerns this formula alone. |

- **Pages 2–4 and 16** give two certificates for the obstruction, examples and additivity for the specified product dictionary. An orbit counts an ordered pair only once even when two of its rectangles cover that pair. This explains the loss on the two colors that stay fixed.
- **Pages 5–12** turn that loss into a positive bound for every code. The eight-cycle entropy constant is exactly $2+\sqrt{2}$. The general argument uses the component bound of Note 6. Lemma 6 uses the finite calculation below.
- **Pages 13–15** give an eight-label construction with six orbits. The two switch states retain a common orbit and use deterministic refinements. The coding argument specializes the common-list method of [Note 3](../Strategies-in-sequence.pdf).

## Reproduce the numerical certificates

In this directory, run with Python 3.10 or later. The verifier uses only the standard library. It reads the integer tables in [channel.json](channel.json) and computes the results without reading the expected output.

```sh
python3 verify.py > actual.json
diff -u results.json actual.json
```

A successful comparison prints no differences. The same checks run with Python optimization enabled. The verification includes the following.

- Matching mixture and pair-weight certificates for all 24 normalized permutations on four colors, plus partner examples on 6, 10 and 14 colors.
- All 384 order comparisons from Lemma 6. The two recursive covers visit 21,444 boxes, including internal nodes, with 10,135 certified leaves and 588 discarded leaves. All splits, logarithm bounds and exponential bounds use integer or rational arithmetic.
- Rational comparisons for the three positive lower margins, including the roundings of the component constants.
- Symmetry and recoverability for all 12 channel rows, 48 traces and 272 supported local transitions. The four pointwise upper certificates use every row. A separate input law gives the lower bound on the fixed channel budget.

The verifier checks the local label updates and the numerical inequalities. The existence of lists covering all traces at arbitrarily large block lengths follows from the proof. The program does not search over all codes or formally verify the analytic arguments.

## Read the data

Colors are numbered from 0 in the JSON file. The swap is (0,1). Label pairs (0,1) and (2,3) exchange, with the four other labels fixed. Normalize each row of weights by its own sum.

| Key | Rows | Columns | Role |
| --- | --- | --- | --- |
| `channel` | Ordered unequal pairs in lexicographic order | Eight labels | Conditional distribution of the first label |
| `cover`, `cover_final` | One each | Eight labels | References for the two terms containing $h$ |
| `initial`, `initial_final` | Four initial colors | Eight labels | References for the two terms containing $b$ |
| `last_cover`, `last_initial` | Eight labels | Four final colors | References for the two terms containing $v$ |
| `law` | Single vector | Twelve ordered unequal pairs | Input witnessing the lower estimate on $U(\pi)$ |

A numerical search over label supports and their mixtures suggested the eight-label structure. Constrained optimization then adjusted its probabilities and the reference distributions to reduce the largest of the four costs. Only the resulting integer weights enter the proof. The exploratory search is outside the verification package and carries no optimality guarantee.

## Rebuild the paper

Use [requirements.txt](requirements.txt) for the PDF dependencies. The paper generator reads [results.json](results.json) for its numerical tables.

```sh
python3 -m pip install -r requirements.txt
python3 paper.py
```

The output is `Transport.pdf`. The [source ZIP](../Transport-checks.zip) contains this directory's six source, data and documentation files. Links to the series and earlier papers resolve in the repository.

AI-assisted research draft for independent review. No claim of priority or peer review.
