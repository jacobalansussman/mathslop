# Learning as a Third Pillar

Representation Note 12 · 22 December 2026 · AI-assisted draft for review

[Paper](../Third-pillar.pdf) · [Series](../README.md) · [Research goal](../../../RESEARCH-GOAL.md)

The paper separates three questions. What has to be remembered? Which local choices can coexist? What does it cost to discover those choices? The storage, linear control, proof and broadcast models have different rules. The general results depend on the arguments in the paper. The programs check specified finite parts. No priority or formal verification claim is made.

## Reproduce the checks

Use the directory containing this file. The five checks use only the standard library. They were tested on CPython 3.12.16. Checks stay enabled under `-O`.

```sh
set -e
python3 -O pivots.py > actual.json
diff -u pivots.json actual.json
python3 -O check.py > actual.json
diff -u results.json actual.json
python3 -O switching.py > actual.json
diff -u switching.json actual.json
python3 -O proof_lab.py > actual.json
diff -u proof_results.json actual.json
python3 -O broadcast.py > actual.json
diff -u broadcast.json actual.json
```

A clean run produces no differences. The proof experiment caches oracle outputs for speed and can use several hundred MB. Its counts charge each logical call even on a cache hit.

## 1. Single swap, pages 2–7

- [pivots.py](pivots.py) enumerates binary subspaces through dimension five and every pair of possible moved-coordinate masks compatible with each stabilizer. It checks the joint rank identity and two endpoint inequalities from page 3. [Rank record](pivots.json)
- [check.py](check.py) checks the 16 relabelings, the integer tables, full coverage of the price region, the direct strategies and 2,080 rational upper inequalities. [Directed arithmetic](directed.py) computes upward binary logarithms by normalizing to [1,2), squaring upward and retaining 48 bits. A final one-unit increment covers the remainder. [Verification record](results.json)
- The new bound is on asymptotic peak label size in bits per trace. The restricted lower certificate belongs to [Note 11](../routing/). The unrestricted lower bound comes from [Note 8](../Transport.pdf). The new construction can condition on both switch values.

### Integer certificate format

Decompress [certificate.json.gz](certificate.json.gz) as gzip JSON. The top-level arrays are `heads` and `cells`. Normalize probability weights by dividing each row by its positive sum unless stated otherwise. Each head stores seven fields.

| Field | Meaning |
| --- | --- |
| sizes | Number of offsets per parent in order |
| weights | Parent weights for each of the 48 traces |
| offsets | One integer initial offset for each trace and parent |
| mu | Left reference distribution given B |
| nu | Left reference distribution given A,B, row 2A+B |
| rho | Right reference distribution given C |
| v | Output weights, row 2D+C, normalized over D at each fixed C and right label |

Traces list unequal pairs (A,Y) lexicographically, followed within each pair by (B,C) in binary order. Recover D by swapping Y when BC is one. Flatten labels by parent, then by increasing offset starting with zero. The right offset is the left offset plus BC modulo the corresponding size. Class index is twice the indicator that A is fixed plus the indicator that D is fixed. The four classes have 8, 16, 16 and 8 members.

Each cell is `[i,j,d,recipes]`. For n equal to 2 to the power d, corners in lexicographic binary order (r,s) use a = (i+r)/(5n) and w = (j+s)/(25n) − 1/25. Evaluate at α = a+w and γ = a−w. Each recipe lists [id,weight] pairs. IDs 0, 1 and 2 denote constant, A and Y. ID k ≥ 3 uses head k−3. Only the affine extensions of the bounds are evaluated outside the physical square. The partition check excludes nested cells and checks total area.

### Optional selector

```sh
python3 -m pip install -r demo-requirements.txt
python3 select_channel.py 8 16 16 8
```

[select_channel.py](select_channel.py) proposes a mixture by numerical linear programming over the six extreme cost expressions. It then checks the rounded weights with rational arithmetic. Supply four nonnegative integer class counts with positive sum. The default [example](selection.json) uses uniform legal traces. Mixture weights are integer ticks normalized by their sum. Optimal solutions may vary across solvers. The global certificate is independent of this demonstration and of the original numerical search. The package contains the final integer witnesses and the local optimizer formula in the paper. It does not reconstruct the exploratory fit or generate large block codebooks.

## 2. Linear updates, pages 8–12

[switching.py](switching.py) uses rational Schur complements to test the forms for m = 2, 3, 4, 6, 9. It checks the threshold, one omitted index up to permutation, and the sign and size of the pulse coefficient. It also checks the graph inequalities on the 27,362 subsets of size at least two across all 1,098 labeled simple graphs on two through five vertices. [Results](switching.json)

The reduction limits the number of distinct extra generators used over the entire schedule. The baseline is free. A convex combination uses every generator in its support. The proof of hardness needs that restriction.

## 3. Proof discovery, pages 13–16

[proof_lab.py](proof_lab.py) compares complete histories, exact formal states, learned continuation keys and current outputs. The learner has basis-query access to promised bilinear rules and a linear terminal readout. It builds reachable spans forward and pulls terminal tests backward. The experiment uses a selected synthetic instance. No transformer training or external proof assistant is involved.

- [Results](proof_results.json) contain all four integer proof counts, expansion counts, width by layer, setup and replay charges, estimates for count arithmetic and the separating context for the bad merge.
- The two exact searches agree on all goal counts. A second rule implementation verifies representative proofs and reconstructed minimum graphs on the original coordinates. The output-only control also returns valid representatives, yet assigns the wrong multiplicities.
- The 9,908 internal fitting contractions, basis elimination and key formation are separate from the oracle-call totals. The additional subset search for shared proofs and post-run witness search are also separate. There is no measured speedup claim.

## 4. Broadcast transitions, pages 17–22

[broadcast.py](broadcast.py) checks the 23-by-23 relation, common-neighbor maxima for pairs and triples on both sides, the 23-box partition and the distinct overlap signatures. The best legal fractions 2/3 and 4/9 explain the factor of two between interior and endpoint coefficients. [Exact record](broadcast.json)

The crossover law is an asymptotic theorem with explicit hypotheses. The script verifies those hypotheses for the example. It does not estimate a limiting slope by extrapolation.

## Rebuild the PDF

```sh
python3 -m pip install -r requirements.txt
python3 paper.py
```

Run beside the included JSON records. The output is `Third-pillar.pdf`. The PDF includes links to the versions of the preceding work used here.
