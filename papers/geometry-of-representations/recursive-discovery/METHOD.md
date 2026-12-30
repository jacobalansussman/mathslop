# How the learner changes

[Overview](README.md) · [Controller comparison plan](PROTOCOL.md) · [Data and labels](finite/README.md)

## Observation language

The [compiler](represent.py) takes a local table and reduces three axes from the inside out. Each step can use minimum, maximum, mean, sum or span (maximum minus minimum). Four input channels give 500 syntactic programs. Some produce the same rankings. Two resulting scores may be combined by average, product, half-difference, minimum or maximum. Single features are scaled separately across the choices of one puzzle. The evaluator integrates uniformly over tied top scores with a tolerance of 1e-10.

| Domain | Inner axis | Middle axis | Outer axis | Channels |
|---|---|---|---|---|
| BookHats | Step | Traversal direction | Simple path of 2–4 edges | Agreement with the chosen arrow, chosen degree, other degree, signed centered step position |
| Noisy W | Opposite position | Candidate label | Variable | Allowed fraction, allowed count, blocked count, allowed minus blocked |
| Search history | Past trial | Token position | Block of a proposed program | Reward, change from previous best, reward minus one, unmatched token, recency |

The mathematical inputs expose structure deliberately. For instance, the centered position at step s along a path of length m is 2s+1−m multiplied by the arrow direction. There is no direct owner collision count in the feature generator. The path encoding nevertheless makes an exact test accessible. The history representation compares tokens at the same position with previously evaluated programs. Its blocks are the operator and its arguments for scoring formulas, or the history channel and its reductions for controllers.

## Bounded search and control

[Search](search.py) generates a menu of ten unused programs. It can abstract a hole in an evaluated expression and refill it, keep one branch of a successful construction, or draw a fresh expression. Only the program chosen by the scheduler gets a reward. Training chooses the polarity on the fitting split. A discovered rule must make a different set of top choices on at least one fitting task from each of the 24 signed input features. It must then exceed the best mean of those signed primitives on separate evaluation cases. The deployed rule is picked by fitting accuracy alone.

The same search routine scores edits to the controller itself. To evaluate one controller, repeat three downstream searches. Give equal weight to the discovery indicator and the chosen rule's accuracy on the guide split. Select the best candidate and compare with the incumbent on four paired downstream runs using a separate gate. Replace only on strict improvement. This measures a change to a specific scheduling rule. The verifier, observation adapters, cost cap and operators remain fixed.

Each controller has three rounds with seven candidates, including the incumbent. Each round charges (7 × 3 + 2 × 4) × 14 = 406 formula trials, giving 1,218 per trained controller before final evaluation. Primitive baselines and novelty diagnostics are extra. The implementation compiles all 500 individual columns without labels, caches repeated evaluations and charges each logical request. These counts do not measure time, memory bandwidth or how much of a proof search was avoided.

| At least one discovery in 14 trials | BookHats | Noisy W |
|---|---:|---:|
| Initial structural search | 68/80 | 41/80 |
| Generation 1 | 66/80 | 38/80 |
| Generation 2 | 66/80 | 37/80 |
| Generation 3 | 61/80 | 37/80 |
| Fixed proposer, same training budget | 62/80 | 37/80 |
| Generation 3 without template reuse at deployment | 73/80 | 45/80 |

These results motivated the additional work on duplicate behavior. The experiments below were developed after seeing this table. They use a different vocabulary and novelty criterion.

## Memory and the diversity experiment

[Memory](memory.py) builds a separate archive for each training replicate using only individual structural features. Every evaluated program contributes its guide accuracy to fragments fixing one or two of its four positions. We subtract the history mean and divide each fragment's total by its support count plus two. Candidate scores sum these shrunk estimates. Each selection takes the best of up to ten random candidates. The fixed arm gathers random experiences and applies this scoring method at deployment. The feedback arm also uses it to acquire experiences after the first round. The [archives and episodes](results/archive.json) include both methods and a transfer arm that drops channel identity and reuses only reductions from the other project.

Training uses three batches of 16 new formulas. The final episode allows 14 more. We remove both archives from the candidate pool for all methods. A rule is behaviorally new if its fitting top sets differ from all signed primitives and from both polarities of every program in either archive. With feedback, expected first-choice success after three batches reached 97.30% on BookHats and 92.47% on Noisy W. Yet on BookHats **none of the 80 selected winners was behaviorally new and better than all signed primitives on test**. Learning to reuse a pattern and discovering a different one are distinct objectives.

[Diversity](diversity.py) checks the top sets of all 500 programs in both directions on support cases before paying for more labels. It discards any direction already represented and reserves both top sets once a candidate is picked. This extra scan is label-free and takes computation. Each arm obtained 14 trials. A winning program is chosen using the fitting labels only.

| Runs with a new rule beating all original features | Uniform | Fixed collection | Feedback |
|---|---:|---:|---:|
| BookHats | 59/80 | 69/80 | 76/80 |
| Noisy W | 57/80 | 75/80 | 78/80 |

On BookHats the seven extra successes came from only two of 20 paired training groups. Noisy W had three group wins, fifteen ties and two losses. These are exploratory comparisons. [Records](results/diversity.json)

[Extrapolation](extrapolate.py) then froze the same fitting choices and signed rules, without any larger graph inputs. It sampled ten edges from the 25 possible edges between two sets of five vertices, rejected disconnected or previously represented graphs and retained the first 24 distinct graphs with seed 301226. We compared every assignment with both the original checker and an independent injectivity test. A connected graph with as many edges as vertices has one cycle. Every valid assignment uses each owner exactly once. Stripping leaves forces their incident edges toward those leaves and leaves two orientations of the cycle. These graphs are a deliberate size and structure shift within the same task. They are neither a random sample of all graphs nor evidence about arbitrary research domains.

## Conditional support tests

[First stage](refine.py) considers four ways to quantify over opposite labels and positions, greedily minimizing false positives while preserving all observed valid actions. For the winning update, if a joint solution exists, each value in that solution has the solution's opposite value as a live partner at each neighbor. Induction keeps every solution value alive through any number of simultaneous passes.

[Second stage](lift.py) tests a tentative singleton restriction and applies the last update one to four times. It skips positions already fixed, retaining them optimistically. The chosen two-pass version requires at least one surviving trial per position. Any genuine solution supplies such a trial. Thus rejection is sound for the shipped quantifiers, including on larger inputs. Acceptance alone is not a proof for arbitrary sizes. Use the [independent exact solver](COLLISIONS.md) to recover a witness. The grammar of this second stage was added by the researchers after seeing the first stage's 18 training errors. This is a separate experiment from controller learning.

The [stress check](stress.py) allows all 512 third planes per three-copy context, including impossible triples. Up to transposing the two remaining roles, fix their order. The first label word affects the available domains only through the subset of labels present. Each nonempty domain is exactly one class of opposite labels with the same observed response vector. Enumerate all such subsets and all multisets of three classes on each side, since the opposite positions can be permuted independently if the third plane is permuted along with them. This gives 1,667 contexts. Representatives can repeat mathematically equivalent cases. Exhaustive label enumeration found 6,926 feasible choices among 853,504 checks. The [four-copy transfer](EXTENDED.md) is a separate restricted slice.

## Reuse

The generated expressions are data, never executable Python. To extend the study, provide label-free local tables with three axes and four numeric channels, group related inputs by family, define an independent verifier and retain strong simple controls. Keep a new project's test labels out of feature design. A change to the hand-written vocabulary should have its own comparison.
