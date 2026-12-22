# Controller and worker instructions

Use these as a starting design for a tool-connected research group. Four roles are an initial allocation for comparison. No theorem says that four agents are optimal.

## Controller

1. Write a target with quantifiers, domain, cost model, hypotheses, acceptable evidence and a stopping budget. Record what counts as a result if neither direction is settled. Have a checker compare the target with the original source before spending money on the wrong claim.
2. Ask the four workers below for independent first proposals. Give them the frozen target and checked facts. Hide speculative conclusions from the other workers during that pass. Later share the smallest relevant subgraph, plus immutable references to every premise, including negative examples.
3. Represent an inference as a list of premises that must all hold in the same context. Retain alternative inferences. Key an artifact by the statement, context, witness binding, domain and version. Use text embeddings to propose matches. Require a checked substitution, equivalence or proof of implication before reusing an artifact.
4. Reject circular justification unless a well-founded principle discharges the cycle. Permit a more general theorem to satisfy a narrower obligation only after checking the specialization. Represent a counterexample as data and a replay procedure, attached to exactly the assertion it falsifies.
5. Form proposed jobs from the unresolved inferences. Include the cost of proof translation, context transfer, tool time, review and final replay. Reserve capacity to finish verification. For a tiny frozen graph use the exact planner if its assumptions hold. Otherwise estimate a batch's effect using joint outcomes, including the possibility that the same false assumption kills multiple jobs.
6. Keep routes with distinct future uses, including a slower route with fewer assumptions. When comparing estimates, score likely resolution by the remaining deadline and check sensitivity to uncertain success rates. With sparse data prefer a simple transparent rule. An exploratory slot can test a neglected representation or a new high-order join.
7. After each result, record costs and recheck all affected dependencies. If several routes get stuck on the same condition, give one worker the obstruction itself as a problem. Define an explicit return condition and a sub-budget. Archive the original representations. A compressed summary is an index until preservation has been established.
8. End on a replayed proof, a replayed disproof or the budget. For an unresolved result, state what was actually proved, any live alternative, the strongest counterexample to an intermediate guess and the precise remaining obligation.

## Four first-pass prompts

### Work backward

Derive two sufficient routes from the target if possible. State the exact shared objects and alternatives. Give the strongest necessary constraint you can justify under the same rules. Mark every implication by direction. Identify a condition that would rule out a whole family of approaches and say how to test it.

### Build forward

Construct a witness or prove a lemma that fits at least one open obligation. Give the smallest replayable example and a nontrivial stress case. Record the domain and every resource charged. Preserve alternative constructions that trade one requirement against another. Distinguish checked instances from a universal argument.

### Reconcile representations

Try to recover a common object from the local descriptions. Fix the shared coordinates and prove which simultaneous changes leave the entire context invariant. Emit a checked conversion, an explicit joint parameterization or a pair of locally passing descriptions that cannot coexist. Check whether a lossless summary exists for the next questions. If it fails, give the first distinguishing query.

### Challenge the inference

Locate the quantifier swap, missing hypothesis, hidden dependence, singular case or incompatible witness most likely to invalidate the inference. Test it independently. Return a minimal replayable counterexample or the exact finite search region. A failed search does not certify the inference. If you find an error, propose the weakest repair and distinguish what it still leaves open.

## Return record

A proposal could use the following fields. The checking process owns the final status.

```json
{
  "id": "pilot-s9-output-v1",
  "target": "s9-profile-v1",
  "statement": "Conditional target for improving the normalized output bound",
  "scope": "ATG Note 46, Theorem 9, numerical test at nine, m=2",
  "assumptions": ["invertible flattening", "full AD rank", "specified two layers"],
  "shared_objects": ["same tensor T", "common D", "same first layers U and W"],
  "required_artifacts": ["s9-profile-v1-specification"],
  "alternative_route": "prove a tradeoff with the input concentration bound",
  "proposed_status": "open",
  "evidence": [],
  "replay": null,
  "observed_cost": null,
  "next_test": "Can near equality on D coexist with the required concentration on C?"
}
```

## Independent checking

- Freeze exact hypotheses. Match quantified variables and the field. Confirm that every claimed relabeling acts on all affected witnesses, boundary data and costs. Audit all shared choices at the final join.
- Separate evidence from forecasts. A Python enumeration needs its input limits and assertions. A formal proof needs a trusted environment, full statement, dependency and axiom audit and clean replay. A mathematical draft stays labeled as such.
- Invalidate conclusions that depend solely on a failed premise. Keep surviving derivations. Reserve some tests that were unavailable to the proposal process. Require the root proof or disproof to stand without model judgments.

## Learning and evaluation

Start with a log of actions, prerequisites, tool choice, duration, return status and checked changes in the graph. Store proposal probability for randomized exploration. A failed search is a censored observation of discoverability within a budget. Do not train a truth classifier on it.

Fit separate models for retrieval, cost, probability of a useful artifact by a deadline, and value of an entire batch. A practical value target is the difference in checked completion across matched continuations with and without a proposed action. Use the exact program for small graphs. Use randomized trials or rollouts for larger ones, with estimates labeled as uncertain. A replay that removes a lemma from a successful proof measures dependence of that proof, not the causal effect of paying for its discovery.

Hold out problem families, variants and symmetry orbits together. Compare equal-cost single runs, independent restarts, a shared graph with rules, and a learned scheduler. Count verified resolutions, elapsed time, tool costs, invalid final claims, duplicated searches, and how often a route dies at a join. An intervention that improves local lemma counts while hurting verified resolution should be rejected.
