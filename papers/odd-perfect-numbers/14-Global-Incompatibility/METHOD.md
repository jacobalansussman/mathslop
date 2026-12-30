# What was learned and how it was checked

[Project summary](README.md) · [Proof](RETURNS.md) · [Recorded replay](replay.log)

The experiments use three kinds of evidence. An exact equivalence check settles the behavior of a finite linear machine at every word length. The algebraic identity below follows by distribution. Checks on generated networks exercise proof steps on finite inputs. Only the written arguments address arbitrary hypothetical odd perfect numbers.

## 1. Building a state space from questions

[language.py](language.py) and [all queries summarized by round, bases, matrices and witnesses](data/language.json)

Each of the ten prime lists in the program defines one induced network. We selected small examples with cycles and variation in branching. Lists share primes and some share whole subgraphs. These exploratory examples do not estimate a population effect.

For primes $p,q$ in a list the number of edges from $p$ to $q$ is $v_p(q^2+q+1)$. The sum in each row is at most two. Label an edge U if $q>p$, D otherwise. Missing supply acts as lost probability. A query on word $w$ returns the integer count $f(w)$ of walks from the first prime back to it spelling $w$, counting multiplicities. Divide by $2^{|w|}$ to recover its probability contribution. Walks may return earlier.

The learner sees counts and separating words. The equivalence checker has access to the underlying graph. This strong oracle is part of the experiment. For background on the supplied model see [learning weighted automata](https://www.cs.ox.ac.uk/people/james.worrell/MA-learning.pdf).

1. Start with the empty word and form a table with entries $f(uv)$ at prefix $u$ and suffix $v$.
2. Select independent rows and columns by rational elimination. Call the resulting invertible square matrix $H$ and the row words $b_i$.
3. Represent a prefix $w$ by the row of answers on the selected suffixes multiplied on the right by $H^{-1}$. Transition by letter $a$ uses the coordinates of $b_i a$ as row $i$. Output uses the column of $f(b_i)$.
4. Compare the guessed and actual machines. Add prefixes and suffixes of a distinguishing word and repeat. Expand by one letter if that word adds no context.

To compare machines, form paired reachable row vectors and test the difference of their outputs. A dependent vector has all its successors in the span of successors of basis vectors. Exhausting the reachable span therefore proves equality for all words. Any $r$-dimensional linear realization factors this table through $r$ coordinates. The nonsingular minor supplies the matching lower bound for the two basic runs.

One eight-prime example grew through dimensions 1, 6, 7 and 8 after witnesses UDUDDD, UDDDDUDDD and UDUDDUDDDUDDD. The ten final dimensions were 2, 3, 3, 7, 8, 7, 8, 6, 9 and 8. We also compared both guesses directly on all 20,470 graph-word pairs of lengths zero through ten.

## 2. Testing reuse and a change of assumptions

[transfer.py](transfer.py) · [Per-network counts and counterexamples](data/transfer.json)

Use the first five learned machines for development. For each short word, test whether any continuation can give a nonzero return, using the span of all reachable output columns. The dual calculation on reachable rows tests suffixes. Pool the allowed prefixes and suffixes by union. A missing context provisionally predicts a zero count on the next graph. On a conflicting nonzero witness or a repeated counterexample, discard the rule and fall back to direct observations. The exact checker always has the last word.

| Strategy on the last five networks | Count queries | Equivalence calls |
|---|---:|---:|
| Learn independently | 521 | 14 |
| Reuse the entire library of selected suffixes | 627 | 14 |
| Use one-letter restrictions | 436 | 14 |
| Use restrictions through two letters | 436 | 14 |
| Use restrictions through three letters | 477 | 15 |
| Start at the largest prime, independent | 538 | 14 |
| Start at the largest prime, one-letter restrictions with repair | 538 | 14 |

A count query means a distinct word actually evaluated on the target during that run. It excludes the cost of developing the prior and the linear algebra inside the equivalence checker. The 16.3% saving is specific to this measure. Choosing the minimum prime explains the successful rule directly. Neither a runtime gain nor general improvement in the ability to learn follows from these results.

## 3. Promoting a quantity into the next search

[invent.py](invent.py) · [Candidate list and first failures](data/invent.json)

For a nonnegative integral transfer table $m_{ij}$, put $a_i=\sum_j m_{ij}$. Give each input a positive mark $\ell_i$ and each output an independent positive integer $a'_j$ and future value $f'_j$. Generate
$$
 \ell'_j=\frac{\sum_i m_{ij}\ell_i-s_j}{a'_j},
 \qquad f_i=\frac{\sum_j m_{ij}f'_j}{a_i}.
$$
The search sees side records. Its grammar allows minimum, maximum or sum of a monomial of degree one or two. On 24 closed examples with sides of size two or three and $s=0$, the first stage selects the sum of $a\ell$. It makes the local term $h=a\ell$ available to the next stage. Requiring dependence on $f$ then selects the sum of $hf$. All 24 opened examples break the uncorrected law. The search over signed corrections picks the sum of $s_j f'_j$ on the right. Indeed
$$
 \sum_i h_i f_i=\sum_{ij}m_{ij}\ell_i f'_j
 =\sum_j (h'_j+s_j)f'_j .
$$
In the full prime graph, $s_j$ in this experiment plays the role of $b_j-(\log2){\bf1}_{j=E}$ in equation (3) of the proof. It is a signed correction, distinct from the symbol for the divisor sum in that note.

Without promotion the degree-two grammar found no law involving $f$. Degree three recovered the same product directly. This tests reuse under a complexity limit. The data generator encodes a transport relation and the search does not choose the grammar. The replay checks 500 further open tables of side lengths 4 through 14. Separately, 154 exact integer product identities check the arithmetic indexing on ten square networks and twelve lists of varying exponents, each with seven future vectors. These controls allow incidence counts that would violate perfection.

## 4. Testing the proof

- [frontier.py](frontier.py) and [records](data/frontier.json) enumerate 260 one- and two-state machines. The specification requires a charge only at a visit, at most one charge, and no missed visit at the end of any prefix. Exact exploration against this specification leaves a unique machine that marks the first visit. The specification already encodes the desired behavior. The same script checks the cost coefficient, 246 starting vertices, 2,460 time choices and 13,530 frontier sums in rational flow models, including 51 deterministic starts.
- [blocks.py](blocks.py) and [records](data/blocks.json) propagate unreturned mass with integer denominators on 20 synthetic strongly connected flows. For 1,916 proper nonempty sets and 16 times apiece, the observed exceptions agree with an independent graph-period computation. A directed three-cycle shows why the singleton renewal bound cannot be applied to sets. The separate arithmetic loop tries every odd candidate Euler-class product from 3 through 100,000. No cycle closed. That cutoff limits a class product only.
- [run.py](run.py) and [square controls](data/squares.json) check 10,983 prime supplier pairs with all primes below 1,500, the relaxed split calculation at lengths 2 through 15, and 4,221 diagonal entries at times 2 through 64 on the ten square networks.
- The [layer](layers/check.py), [residual](residual/check.py) and [rank](circuits/check.py) scripts exercise their companion arguments. Their outputs appear in the same replay log.

The first-visit experiment and the controls were designed alongside the proof. The mathematical reasoning connecting local identities to an all-time bound was done separately. No learner generated or formally certified that proof.
