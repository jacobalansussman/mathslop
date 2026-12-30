# Evaluation design

The earlier lab developed the twelve baseline features and the weighted Noisy W rule on the three-copy collection. These constructions are familiar. The internal rotations measure behavior on withheld canonical objects within them. They are exploratory. We report the original weighted rule separately as a strong competitor.

## Labels and access

One task is one canonical graph or one orbit. An action is an orientation or a partial source assignment. Only mixed menus are included. Tie credit is the fraction of top-ranked actions that actually work. Every task has weight one. No source name, label, joint feasibility flag, rank in the source enumeration or numerical action identifier is a candidate feature. The evaluator may cache calculations. Tests and diagnostics with hindsight have no influence on the deployed rule.

## Search

The raw arm can combine the original 12 scalar features. The structural arms can also draw a local channel and three typed reductions, or combine two scalar programs. All sides can fit polarity and use up to 14 labeled trials in a final episode. Seeded random, favoring good parents, and an exhaustive sweep over 500 single structural programs offer cheap and expensive controls. We also compare using and omitting reusable partial programs. The recursive arm and fixed-proposer control each train for three rounds, keeping a successor only on strict development improvement. Both can update the downstream controller. Only the recursive arm uses its current representation of history to rank potential successor controllers.

Shuffle sorted canonical IDs with Python Random(72351), assign modulo five, rotate train, guide, gate, support and test. Fit on train, choose a controller on guide, gate on a separate development split. Then discover on support, evaluate on test. Five rotations and four training replicates, each with four final episode seeds, per project. Seeds and objects are shared by the arms. These are paired comparisons, not independent mathematical samples. Report the mean of the per-rotation rates. A discovery requires different top sets from all signed primitives on fitting data and better mean first-choice success on evaluation than every signed primitive. Compare the rate of finding one with accuracy of the chosen rule. The hindsight best primitive is used only for diagnostics and discovery scoring.

## Larger transfer

Before scoring the four-copy data, freeze every noisy-w support winner from every arm above. The primary transfer metric is mean per-rule expected success across the 119 mixed four-copy orbits with four distinct neighborhoods. Also deploy the most frequent signed winner of the final recursive method across these episodes, breaking ties lexicographically. No adaptation or selection by four-copy performance. Use exact fractions for this consensus rule and the old weighted rule. This is a size shift in the same research construction. Input truth tables are shared, orbit representatives are distinct. This is a design note, not a registered or blinded trial.

Count discovery effort separately from training and inference. No claims about equal CPU time or theorem proving follow from equal numbers of labeled programs.
