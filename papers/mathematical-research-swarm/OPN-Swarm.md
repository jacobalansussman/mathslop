# A small swarm for odd perfect numbers

_MathSlop · Research protocol for Jacob A. Sussman · 23 December 2026 · AI-assisted working note_

Begin with the current MathSlop results in §2. The paper ends at §8. Appendix A contains reusable briefs and an initial research state. Appendix B supplies the optional arithmetic replay.

## 1. Launch

*A research protocol for Gemini in Google Antigravity*

**Abstract.** Gemini starts with MathSlop’s existing arguments, corrections, computations and Lean records. Its first job is to identify what is still missing from the strongest routes to a proof. This paper gives a small team a method for choosing the next attempt, a deduction about Euler exponents and two tests of what the team must remember. The existence question remains open.

### Paste this into Antigravity

```text
/goal Read https://raw.githubusercontent.com/jacobalansussman/mathslop/main/papers/mathematical-research-swarm/OPN-Swarm.md and follow it. Start from the latest MathSlop odd-perfect-number results, corrections and Lean audits on main. Record the revision, resume any local checkpoint and build on the strongest applicable results. Direct a small team of subagents to prove that no odd perfect number exists or verify a counterexample. Check each advance independently, save progress locally and continue after each checkpoint. Apply section 8 before declaring success.
```

Use one active goal. Starting another in the same conversation cancels the first. Goal mode can wait for helpers. Give each subagent the relevant source paths, assumptions and precise open claim, since it can start without the parent’s history. [1]

### First assignments after reading MathSlop

| Role | What to bring back to the coordinator |
| --- | --- |
| Review the record | Read the sources in §2. Match the local checkpoint to the current revision. Identify the strongest applicable result and a correction that limits its use. |
| Extend a result | Choose a live gap in the deletion or cancellation argument. Propose one lemma that would close it and identify which cases would remain. |
| Try to break it | Test the proposed implication against existing counterexamples and the examples in §5. State the precise domain of any failure. |
| Reconcile | Check that joined claims use the same primes, exponents and cut. Save the evidence, update the remaining cases and dispatch the next round. |

With two workers, let one construct and the other challenge. The coordinator reviews the prior record and reconciles results. With one worker, separate the passes and flag any pending independent review.

## 2. Start from the MathSlop record

*A fresh workspace already has a research history. Import it before opening a new line of attack.*

Open [MathSlop](https://github.com/jacobalansussman/mathslop) on the main branch. Record the commit SHA and read the [odd perfect numbers index](https://raw.githubusercontent.com/jacobalansussman/mathslop/main/papers/odd-perfect-numbers/README.md), [scope and open questions](https://raw.githubusercontent.com/jacobalansussman/mathslop/main/papers/odd-perfect-numbers/SCOPE.md), [cancellation index](https://raw.githubusercontent.com/jacobalansussman/mathslop/main/papers/odd-perfect-numbers/12-Cancellation/README.md) and [Lean guide](https://raw.githubusercontent.com/jacobalansussman/mathslop/main/papers/odd-perfect-numbers/lean/README.md). Read the underlying note for each result you plan to use. Match the claims to the same revision. The cited snapshot [3] is a starting point. Check later changes first.

### What to carry forward

| Source | Reusable result and the next unresolved question |
| --- | --- |
| [LP2](https://raw.githubusercontent.com/jacobalansussman/mathslop/main/papers/odd-perfect-numbers/12-Cancellation/Linked-primes-and-deletions-2026-12-21-LP2.md) and [SN3](https://raw.githubusercontent.com/jacobalansussman/mathslop/main/papers/odd-perfect-numbers/12-Cancellation/Square-numerators-and-Euler-returns-2026-12-21-SN3.md) | Deleting the smallest regular prime power forces an external square numerator after dividing out two. Keep the same missing prime through both cancellations. Can one prove the inequality in §3 for every surviving case? |
| [SF5](https://raw.githubusercontent.com/jacobalansussman/mathslop/main/papers/odd-perfect-numbers/12-Cancellation/Shared-supply-2026-12-21-SF5.md) and [FS27](https://raw.githubusercontent.com/jacobalansussman/mathslop/main/papers/odd-perfect-numbers/12-Cancellation/Fixed-slack-finiteness-2026-12-22-FS27.md) | Use the supplier graph to track every target. The FS27 draft gives finiteness at fixed cancellation slack. Find an argument that covers unbounded slack. The two notes use different quantities denoted by the same symbol $\Delta$. |
| [FM33](https://raw.githubusercontent.com/jacobalansussman/mathslop/main/papers/odd-perfect-numbers/12-Cancellation/Exact-cut-denominators-2026-12-23-FM33.md) to [FM35](https://raw.githubusercontent.com/jacobalansussman/mathslop/main/papers/odd-perfect-numbers/12-Cancellation/Odd-collision-DAG-2026-12-23-FM35.md) | Keep FM34’s correction. A denominator records total supply but loses supplier multiplicity. FM35 rules out cycles of odd internal edges under its canonical hypotheses. Bound how much the terminals can absorb together. |
| [FM39](https://raw.githubusercontent.com/jacobalansussman/mathslop/main/papers/odd-perfect-numbers/12-Cancellation/Pell-shift-tensor-2026-12-23-FM39.md) | The four shifted Pell quantities form a rank-one matrix. The proposed bounded transverse gcd fails. Any new attempt on this branch should exploit simultaneous primality or a global capacity restriction. |

### Turn the reading into a research decision

For each candidate route, save its exact claim, file, section, assumptions, supporting evidence and first open implication. Attach any superseding correction. Recheck only the dependencies needed for the next step. Preserve prior evidence and label any uncompiled Lean source or unverified input.

> **First checkpoint**
>
> Name the result being reused, the gap it leaves, the proposed extension and the test that could refute it. Dispatch that extension immediately. If a newer note closes the gap, follow its first unresolved consequence. Use §§3–5 as a worked route when it is still relevant.

## 3. Delete the smallest regular component

*A square can contain several primes. The missing component must be a power of just one.*

Let $\sigma(n)$ sum the positive divisors of $n$. The goal is $\sigma(N)\ne 2N$ for every positive odd $N$. For a hypothetical solution, each exact prime power $p^a\parallel N$ contributes a row $\sigma(p^a)$. For every odd prime $q$, including primes outside the support, require

$$
\sum_{p^a\parallel N} v_q(\sigma(p^a))=v_q(N),\qquad v_2(\sigma(N))=1.
$$

Here $v_q$ counts the exponent of $q$. An odd exponent makes a row even, so precisely one exponent is odd. Its prime $Q$ and exponent $\alpha$ are both $1\pmod{4}$, since otherwise that row is divisible by four. Call every other component regular. Nielsen’s bound of at least ten distinct primes leaves at least eight regular components after deleting one of them. [2]

### A sufficient conjecture

For any odd $m=Q^\alpha s$ with $Q,\alpha\equiv 1\pmod{4}$, $Q$ prime, $\alpha>0$, $Q\nmid s$ and $s=t^2$ having at least two distinct prime divisors, write

$$
\frac{\sigma(m)}{m}=\frac{2A}{D},\qquad \gcd(2A,D)=1,\qquad b=\min_{p^a\parallel s}p^a.
$$

> **Open target  /  external prime power**
>
> Assume $\sigma(m)<2m$ and $A=r^{2h}$ for a prime $r\nmid m$ and integer $h\geq1$. Prove $A\geq b$. This restricts the square-numerator question in LP2 and SN3 to exactly the kind of numerator a deletion produces. [3]

**Why this would suffice.** Choose the smallest regular component $X=r^{2h}$ of $N$ by its full value and put $m=N/X$. Multiplicativity gives

$$
\frac{\sigma(m)}{m}=\frac{2X}{\sigma(X)}<2.
$$

The denominator is odd and coprime to $r$, so $A=X$ and $D=\sigma(X)$. Distinct prime powers cannot tie. Hence $A<b$, contrary to the target. This implication uses no height conjecture.

### If a counterexample appears

Keep the witness. Check $D=\sigma(A)$ directly. If it holds, coprimality gives $\sigma(mA)=2mA$ and the resulting odd integer must be verified independently. If it fails, the witness refutes only the proposed strengthening. Retain the denominator equation and continue with the exact problem.

## 4. Which Euler exponents survive?

*For a fixed square part and Euler prime, the reduced denominator gives a finite list of candidates.*

Write $\sigma(s)/s=B/C$ in lowest terms. Put $\alpha=2d-1$ with $d$ odd, $H_d=\sigma(Q^{2d-1})/2$, $g=\gcd(B,Q^\alpha)$ and $c=\gcd(H_d,C)$. Since $Q$ divides neither $C$ nor $H_d$, direct cancellation gives the SN3 identities [3]

$$
A=\frac{B}{g}\cdot\frac{H_d}{c},\qquad D=\frac{Q^\alpha}{g}\cdot\frac{C}{c},\qquad H_d=\frac{Q^d-1}{Q-1}\cdot\frac{Q^d+1}{2}.
$$

For an external $A=r^{2h}$, both factors of $A$ are powers of the same $r$, allowing $1$. Thus $B=Q^u r^j$ with $u\leq\alpha$ and $0\leq j\leq2h$. Both factors of $H_d$ are odd and coprime, since any common prime would divide both $Q^d-1$ and $Q^d+1$. At least one whole factor must divide $C$. If each had an unabsorbed prime, coprimality would force two different primes into $A$. Both factors are at least $Q^{d-1}$, giving the independent size check $Q^{d-1}\leq C$.

### A test using multiplicative orders

Let $O_C$ be the set of multiplicative orders of $Q$ modulo primes dividing $C$. Let $K_d$ be the divisors of $2d$ greater than one. Each $k\in K_d$ occurs as the order of $Q$ modulo an odd prime dividing $H_d$, by the primitive divisor theorem [2]. Indeed $Q$ is odd, and $Q+1\equiv2\pmod{4}$ exceeds two, excluding the exceptional cases. Such a prime divides neither $Q-1$ nor $2$.

Each missing order needs a distinct prime outside $C$, because a prime gives just one order. Every such prime survives in $H_d/c$, which has at most one prime divisor. Since $2d$ has $2\tau(d)$ divisors, we obtain the following bound. Here $\tau$ counts divisors and $\omega$ counts distinct prime factors.

$$
|K_d\setminus O_C|\leq1,\qquad \omega(C)\geq2\tau(d)-2.
$$

For $d>1$, at least one of $d,2d$ occurs in $O_C$. Each observed order yields at most one such odd $d$ by removing at most one factor of two. Keep $d=1$ separately. There are at most $1+\omega(C)$ candidates for fixed $s,Q$. This bound can grow with $s$.

> **Reject whole families**
>
> Set $R=B/Q^{v_Q(B)}$ and $T_e=R H_e/\gcd(H_e,C)$. If $e\mid d$, then $H_e\mid H_d$, so valuation by valuation $T_e\mid T_d\mid A$. In the search for $A<b$, reject all odd multiples of $e$ if $T_e\geq b$, if $\gcd(T_e,m)>1$ or if it has two different prime factors. Odd multiplicity alone can become even later.

If $Q\nmid B$, do not silently drop that case. Then $B\mid A$ and $Q^\alpha\mid D$. For $A<b$, the inequality $\sigma(m)>m$ gives $D<2A<2b$. Thus for fixed $s$, inspect eligible prime divisors of $B$ and, only when $B<b$, eligible primes outside $B$ below $2b$. This is a finite recipe per input. There is no upper bound here on $s$.

## 5. Two ways to lose the witness

*Use these examples as regression tests whenever an agent proposes a smaller representation.*

### 1   Two locally small factors can disagree

Take $t=13\cdot61=793$ and $Q=97$. Since $\sigma(13^2)=3\cdot61$ and $\sigma(61^2)=3\cdot13\cdot97$, the reduced ratio is $B/C=873/793$. Here $b=169$, $R=9$ and $H_1=49$ is coprime to $C$. In the SN3 example [3], each contribution is a square below $b$.

$$
T_1=9\cdot49=441=3^2\cdot7^2.
$$

No power of one prime can contain that product. Since $1\mid d$, this rejects every allowable Euler exponent for this $s,Q$. This is a valid family exclusion. It says nothing about other square parts.

### 2   Identical orders can hide a second prime

Use a deliberately relaxed denominator $C$ with $Q=5$, $d=3$. We have $H_3=1953=3^2\cdot7\cdot31$. Both denominators have prime support $\{3,7\}$. The required orders are 2, 3 and 6. Both profiles lack order 3, witnessed by 31. Only one has room for both copies of 3.

| Capacity C | Orders present | Unabsorbed part of H | One prime at most? |
| --- | --- | --- | --- |
| 63 = 3² × 7 | 2 and 6 | 31 | Yes |
| 21 = 3 × 7 | 2 and 6 | 3 × 31 = 93 | No |

An order summary can reject some cases. It cannot certify the remaining ones. These two capacities are abstract inputs. Neither is asserted to come from a particular square part.

### A reproducible stress test

For $Q\in\{5,13,17,29,37,41\}$ and $d\in\{1,3,5,7,9\}$, take every $C\mid H_d$. Count each triple once. The stricter test asks whether $H_d/C$ is one or a prime power. It does not test the other conditions on $A$.

- **8,041** capacity profiles
- **4,564** pass the order test
- **195** pass the stricter test

A separate SymPy calculation reproduced all three counts. The companion Markdown includes a standard-library replay and 18,245 direct checks of the reduction formulas. These figures describe the chosen test set. They give no estimate of the probability of an odd perfect number.

> **How this changes the next assignment**
>
> Retire the claim that the order test suffices. Keep the necessary direction as a cheap filter. Ask the next worker to compare the exponent demanded at each prime with the exponent actually available. The two profiles above must now produce different answers.

## 6. Choose the next batch of work

*The neural analogy changes how Gemini allocates effort. Mathematical evidence decides which claims survive.*

The MathSlop swarm experiment gave a scheduler a six-piece certificate with known success probabilities. Keeping the links between complementary pieces raised mean completion from 46.86% to 63.33% on held-out configurations. Those are synthetic results. Use the underlying idea here by keeping track of which pieces would finish a proof together. [4]

### A loop for one coordinator

| Step | Action after each return |
| --- | --- |
| 1   Retrieve | Use the open claim as a query. Retrieve four kinds of evidence separately. Look for a direct lemma, an analogous construction, a missing common witness and a counterexample. Send the exact claim, dependencies, scope, time budget and required output to each worker. |
| 2   Diversify | Give workers different operations on the same problem. Keep first proposals separate so they can expose different assumptions. Then share the smallest disagreement. Each worker owns a separate draft. Only the coordinator edits the shared state. |
| 3   Combine | List alternative proofs as OR choices. Within each proof, mark premises that must all hold as AND requirements. Check substitutions and common witnesses before merging. Store an explicit derivation for every accepted step. |
| 4   Learn | Trace an error to the first unsupported inference. Revoke that derivation and replay dependent claims through any alternatives. Record the counterexample, elapsed effort and change in the proof. A timeout measures the attempt, never the truth of the claim. |

### A decision rule Gemini can run by hand

Within a fixed proof plan keep only inclusion-minimal sets of missing claims for deciding completion. For example, let $L$ cover $d=1$, $H$ cover $d>1$ directly and $J,K$ cover the latter by complementary cases. The unfinished routes are $\{L,H\}$ and $\{L,J,K\}$. Once $J$ is checked, schedule $L$ alongside the cheaper credible attempt at $H$ or $K$. Preserve the alternative and the proof that the cases cover everything.

> **Feedback rule**
>
> Check proposed solutions first. Next favor a missing claim shared by live routes, then a test that separates rival explanations. Break ties by review cost and checked advances per worker-hour. Every third round, try a different representation. After two unchanged rounds on a claim, change the method or the test. Keep the root fixed. These are adjustable defaults.

Retrieval imitates attention. Workers act as specialists. Tracing a failed check to its earliest premise changes the next assignment without retraining a model. The design draws on [5].

## 7. Recurse on the obstruction

*When two attempts fail for the same reason, give a worker that shared failure as a new mathematical problem.*

### First round on the open cases

**Low exponent.** Set $d=1$, so $u=0$ or $1$. For $u=1$, write $B=Q r^j$. Then $A=r^j(Q+1)/(2c)$ and $D=C/c$ with $c=\gcd((Q+1)/2,C)$. Seek an upper bound on $c$ strong enough to force $A\geq b$, or construct a deficient counterexample respecting the same $r$. For $u=0$, try to prove $B\geq b$ on the restricted class $B=r^j$ with $r\nmid s$. Keep $j=0$ in the first case.

**Higher exponents.** For each surviving $d>1$, tag every order in $K_d$ with its possible prime suppliers. If an order is missing, its prime must be $r$. When $j>0$, $R$ already fixes $r$. Test whether this same prime can account for every excess valuation while the other factor of $H_d$ divides $C$. Seek an obstruction uniform in $s$, or an infinite family defeating a proposed estimate.

### How to use recursive arithmetic tensor geometry

Treat each constraint as a table of allowed assignments. Multiply the zero-one indicators on the same $(s,Q,d,r,h)$ and maximize over a private variable only after its last use. With unbounded domains, work symbolically or state explicit limits. Every surviving entry needs witnesses or a valid lifting theorem before it can establish existence.

If the table becomes too large, ask which two states the next operation can distinguish. The second example in §5 forces prime exponents back into the state. Now ask the same question about the failed proofs. Preserve a counterexample as a test for all later summaries. Only reuse a symmetry after proving it preserves every linked row, label and arithmetic condition. Independently renaming the prime in one table destroys the shared witness. [6]

### Other routes worth keeping alive

| Branch [3] | Next job and limit of its conclusion |
| --- | --- |
| FM33–35 | For a target $q$, total supply hides who supplied it. For row contributions $e_i$, keep the labels and sum the pair products $e_i e_j$ over $i<j$. Try to charge all odd paths ending at the same target against one exponent budget. Also cover empty canonical families. |
| FM36–39 | The Pell argument with incoming label 5 treats one even terminal at label 3. Use FM39 to avoid repeating the failed gcd test. Other labels and edges across the cut remain open. |
| FS27 | The draft bounds size at each fixed cancellation slack. Seek a bound independent of the slack or rule out the unbounded case directly. Even global finiteness would leave all remaining candidates to exclude. |

## 8. Leave a proof another run can check

*Every checkpoint should tell a fresh coordinator exactly what changed and what remains open.*

Use a dedicated local folder. Read the current project notes and corrections on startup. Record the revision used. If later notes supersede this snapshot, audit the changed step before adopting it. Check the saved work before dispatching a duplicate job.

### The minimum persistent record

| Local file | Write enough to resume without the chat |
| --- | --- |
| opn/STATE.md | Root status, MathSlop commit, results reused, corrections, open cases, pending jobs and the next falsifiable test. Update after each round. Resume here. |
| opn/claims.jsonl | Append one versioned entry per inference. Include exact statement and domain, premises, shared bindings, evidence path, replay command, reviewer, status, cost and next test. Preserve superseded versions. |
| opn/runs/ | Separate worker directories by round and role. Keep arguments, rejected examples, code, tool versions, bounds, outputs and verification logs. Save checked evidence before discarding any worktree. |

**Example handoff.** The order test is necessary. Sufficiency fails for $Q=5,d=3,C=21$ in the relaxed model. Preserve the necessary implication. Reopen claims relying on its converse. Next test whether the surviving order can meet the exact $C$ supplied by a square part. Root status OPEN.

### Completion tests

**Proof.** Have a fresh reviewer reconstruct the argument from the original quantifiers. Require coverage of unbounded primes, exponents and support, all exceptional cases and every dependency. Resolve circular uses, unproved hypotheses and computational gaps. For Lean, require the exact theorem, pinned dependencies, clean build, no placeholders and an axiom audit. Call an uncompiled file a draft.

**Counterexample.** Verify a positive odd integer, certify its full prime factorization, multiply the factors back and recompute its divisor sum independently by exact arithmetic. If neither outcome survives, keep working. On cancellation or a hard resource limit, leave a resumable OPEN checkpoint. Never mark a conjecture solved because the queue went quiet.

### Sources and scope

[1] Google Antigravity • [Goal mode](https://antigravity.google/docs/commands/goal/) and [custom subagents](https://antigravity.google/docs/subagents/).

[2] P. P. Nielsen • [Odd Perfect Numbers, Diophantine Equations, and Upper Bounds](https://mathdept.byu.edu/~pace/BestBound_web.pdf) and [Odd Perfect Numbers Have at Least Nine Distinct Prime Factors, Lemma 3](https://mathdept.byu.edu/~pace/NotEight_web.pdf).

[3] MathSlop • [Cancellation series](https://github.com/jacobalansussman/mathslop/tree/688c9fade0404418ddfffa42fa01df3a440adcaf/papers/odd-perfect-numbers/12-Cancellation/) · LP2 §5, SN3 §§1, 4, ES20, FS27 and FM29–39. Working drafts at [688c9fade0](https://github.com/jacobalansussman/mathslop/commit/688c9fade0404418ddfffa42fa01df3a440adcaf).

[4] MathSlop • [A mathematical research swarm](https://github.com/jacobalansussman/mathslop/tree/688c9fade0404418ddfffa42fa01df3a440adcaf/papers/mathematical-research-swarm/) and [worker protocol](https://github.com/jacobalansussman/mathslop/blob/688c9fade0404418ddfffa42fa01df3a440adcaf/papers/mathematical-research-swarm/source/Protocol.md).

[5] Lample et al. · [HyperTree Proof Search](https://arxiv.org/abs/2205.11491) · Gottweis et al. · [Towards an AI co-scientist](https://arxiv.org/abs/2502.18864) · [AlphaEvolve](https://deepmind.google/blog/alphaevolve-a-gemini-powered-coding-agent-for-designing-advanced-algorithms/).

[6] MathSlop • [Research goal](https://github.com/jacobalansussman/mathslop/blob/688c9fade0404418ddfffa42fa01df3a440adcaf/RESEARCH-GOAL.md) · [Recursive ATG](https://github.com/jacobalansussman/mathslop/tree/688c9fade0404418ddfffa42fa01df3a440adcaf/papers/recursive-atg/) · [Representation, Note 12](https://github.com/jacobalansussman/mathslop/tree/688c9fade0404418ddfffa42fa01df3a440adcaf/papers/geometry-of-representations/) · [Learning](https://github.com/jacobalansussman/mathslop/tree/e725cef03c2c8482eda46d7b4e9d99f9687d03ac/papers/geometry-of-learning/) · [Proof geometry](https://github.com/jacobalansussman/mathslop/tree/688c9fade0404418ddfffa42fa01df3a440adcaf/papers/analytic-geometry-of-proofs/).

## Appendix A. Working instructions for the coordinator

The following templates belong to the local research workspace. Use the existing project equivalents if present. Read prior work before creating anything. Do not replace an existing ledger with the example below.

### Load the existing MathSlop work

Use the public [MathSlop repository](https://github.com/jacobalansussman/mathslop) as the starting research record. Resolve its main branch to one commit. Use a clean local checkout or the raw files linked in §2, replacing the branch name in each raw URL with that commit when possible. Keep the public project read-only. Record new work separately. If a raw link fails, open the matching path in the GitHub repository or a local checkout.

1. Read the four indexes in §2 and the actual notes supporting the selected branch. Read the [core-product counterexamples](https://raw.githubusercontent.com/jacobalansussman/mathslop/main/papers/odd-perfect-numbers/07-Cancellation/Odd-perfect-core-counterexamples.md), the [06:55 correction](https://raw.githubusercontent.com/jacobalansussman/mathslop/main/papers/odd-perfect-numbers/11-Results/0655.md) and [FM34 on supplier multiplicities](https://raw.githubusercontent.com/jacobalansussman/mathslop/main/papers/odd-perfect-numbers/12-Cancellation/Collision-signatures-2026-12-23-FM34.md) before reusing the affected claims. Check the latest cancellation notes beyond FM39.
2. Save a short inventory in `opn/STATE.md`. For each reused claim include the commit, path, section, quantifiers, evidence status, corrections, dependencies and precise gap. A Lean theorem may still have explicit hypotheses. Check the exact statement and any build evidence. Reproduce the relevant checks where feasible.
3. Compare this inventory with the previous local checkpoint. Retain useful local work. Reopen only dependent inferences if an upstream claim changed. Reserve the first original research attempt for the strongest unresolved implication. Do not spend the campaign reproducing known results or indexing the repository.
4. If the current revision is inaccessible, use the latest available dated checkout or the cited snapshot. Mark the gap in coverage and retry access on resumption. If only this brief is available, work from its recorded results and mark them pending source review. Never claim a repository review that did not occur.

### Start or resume a round

1. Read the latest checkpoint. Recheck the first unresolved dependency against its actual evidence. At each new session and before reporting a solution, compare main with the recorded revision. Incorporate relevant changes. Skip completed work unless a correction or a new dependency requires a new check.
2. Choose the smallest set of complementary jobs with a clear return test. Reserve a review pass. Start with two or three workers when available. State the resource limit for each attempt and use permitted local resources. Give each worker only its assignment and the evidence needed for it. Do not launch nested teams.
3. Reconcile each result before issuing the next batch. Keep the same symbols bound to the same integers. A conditional result can illuminate an open route without discharging the hypothesis. Treat a calculation on a finite box as evidence only on that box.
4. If two methods rely on the same unproved lemma, give one worker that lemma and one worker the task of bypassing it. If an experiment changes no proof obligation, name the new distinction it can reveal before extending its range.
5. Record and check the change. When a new lemma closes a branch, identify the remaining branches and the coverage argument immediately. If a worker times out, salvage checked partial work and reassign a smaller or different question. A checkpoint never ends an active research goal.

### Adapt the team after each round

Keep one short record of how a choice paid off. Save the open case, method, check cost, outcome and what decision became possible. A useful change either discharges an obligation, eliminates a proposed inference with a witness, splits a previously indistinguishable case or supplies a verified conversion between two representations. Do not award progress for extra files, repeated restatements or larger searches that leave the same unresolved range.

When two proposals complement each other, evaluate their combination. On the saved proof graph remove each result in turn and check which verified routes remain. If both are needed, schedule them together in similar cases. This checks dependence within that argument. It cannot tell you the general success rate of a method. Preserve unfamiliar routes with occasional exploratory attempts.

When a route stalls, send one worker to look for a different theorem or representation and another to derive the weakest missing implication backward from the original target. Compare their outputs on the same witness. Accept a new route only with a written explanation of how it could reach the root. If an attempt requires an extra hypothesis, log exactly where that hypothesis must be discharged.

Two external stress cases can help the reviewer catch scope errors. A [2026 minimal-prime preprint](https://arxiv.org/abs/2607.04365) reports several branches indexed by the smallest prime divisor. Our deletion chooses the smallest full regular prime power. Those choices need not agree. A [2026 Ochem–Zelinsky preprint](https://arxiv.org/abs/2607.19746) studies exactly one even exponent greater than two. Check its assumption before attempting any transfer. Neither preprint is a dependency of the proof in section 4.

### Example state after importing existing results

```text
OPEN    OPN    For every positive odd integer N, sigma(N) differs from 2*N.
SOURCE  Record the actual MathSlop main commit, paths and corrections checked.
REUSE   LP2 section 5 and SN3 section 1 for the deletion and cancellation formulas.
ROUTE   Use the example below only if this gap remains live after the current review.
PLAN    Prove the external prime-power inequality from section 3.
LINK    Independently verify the deletion proof and the distinct-prime input.
CASES   L0 (d=1,u=0), L1 (d=1,u=1), H (odd d>1).
COVER   u=v_Q(B) <= 2*d-1 by externality. Verify this before relying on the split.
AUDIT   Check the prime-order theorem and verify both examples in section 5.
NEXT    For L1 bound gcd((Q+1)/2,C) using the actual reduced C of s.
PIVOT   If the inequality fails, retain D=sigma(A) as an exact extra requirement.
STATUS  No root proof. No counterexample to the root.
```

### A brief to reuse for any worker

```text
Work on [claim ID and version] under [quantified assumptions].
Build on [MathSlop commit, file, section, checked status and corrections].
State the advance beyond that result. Keep [shared integers, rows and cut] fixed. Use [checked premises and paths].
Try [specific operation] in [representation] within [attempt budget].
Return one checkable derivation, a counterexample to a named implication,
or an explicit unresolved step with the most informative next test.
Give the exact scope, evidence path, replay procedure and cost.
Do not promote your own result or edit another worker's evidence.
```

### Example evidence entry

```json
{"id":"order-sufficiency-v1","scope":"relaxed model, C divides H_d","statement":"At most one missing order implies H_d/C has at most one prime divisor","binding":{"Q":5,"d":3,"C":21},"evidence":"H=1953, orders present {2,6}, missing {3}, H/C=93=3*31","effect":"reject only this converse","status":"refuted","replay":"python3 replay.py","review":"repeat the exact division before importing"}
```

For a review, supply the frozen statement before the proposed proof. Ask for an independent derivation or disproof first. Then compare proof steps and ask the reviewer to identify the earliest mismatch. Distinguish OPEN, DRAFT, FINITE, CONDITIONAL, REVIEWED, KERNEL-CHECKED, REFUTED and STALE. Record the assumptions and range even when a proof assistant accepts the statement.

For a successful root proof, leave the full argument, dependency list, coverage proof, reviewer report and commands for every calculation in the workspace. On a forced interruption, preserve the exact next claim and the last working replay command. Do not publish, send, schedule work or change permissions as part of this protocol.

## Appendix B. Replay the arithmetic checks

This Python 3.10+ script uses only the standard library. Save the block as `replay.py` and run `python3 replay.py` with assertions enabled. For each order profile, the capacity is a divisor of the Euler half-sum. The direct reduction checks use every odd integer $3 \leq t < 2000$ with at least two distinct prime divisors, the same six eligible Euler primes excluding divisors of $t$, and the same five indices. They include abundant cases.

```python
# Python 3.10+ standard library. Keep assertions enabled.
from fractions import Fraction
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Run without -O")

def factor(n):
    out = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        out[n] = 1
    return out

def divisors(f):
    ds = [1]
    for p, a in f.items():
        ds = [n*p**i for n in ds for i in range(a+1)]
    return ds

def order(q, p, bound):
    x = 1
    for k in range(1, bound+1):
        x = x*q % p
        if x == 1:
            return k
    raise AssertionError((q, p, bound))

def half(q, d):
    return (q**(2*d)-1)//(2*(q-1))

def outside(n, c):
    return n//gcd(n, c)

def sigma_square(t):
    return prod(sum(p**j for j in range(2*a+1))
                for p, a in factor(t).items())

qs = [5, 13, 17, 29, 37, 41]
ds = [1, 3, 5, 7, 9]
total = loose = exact = 0
for q in qs:
    for d in ds:
        u, v = (q**d-1)//(q-1), (q**d+1)//2
        h = half(q, d)
        assert u*v == h and gcd(u, v) == 1
        primes = {**factor(u), **factor(v)}
        needed = set(divisors(factor(2*d))) - {1}
        orders = {p: order(q, p, 2*d) for p in primes}
        assert needed <= set(orders.values())
        for c in divisors(primes):
            total += 1
            have = {k for p, k in orders.items() if c % p == 0}
            passes = len(needed-have) <= 1
            loose += passes
            if sum((h//c) % p == 0 for p in primes) <= 1:
                exact += 1
                assert passes and (c % u == 0 or c % v == 0)
                assert d == 1 or d in have or 2*d in have
            for e in divisors(factor(d)):
                assert outside(h, c) % outside(half(q, e), c) == 0
assert [outside(half(5, 3), c) for c in (63, 21)] == [31, 93]
assert Fraction(sigma_square(793), 793**2) == Fraction(873, 793)
assert outside(half(97, 1), 793)*9 == 441
print("profiles, order pass, residual pass:", total, loose, exact)

cases = 0
for t in range(3, 2000, 2):
    if len(factor(t)) < 2:
        continue
    s, S = t*t, sigma_square(t)
    B, C = S//gcd(S, s), s//gcd(S, s)
    for q in qs:
        if t % q == 0:
            continue
        R = B
        while R % q == 0:
            R //= q
        for d in ds:
            w, H = q**(2*d-1), half(q, d)
            numerator = B//gcd(B, w)*outside(H, C)
            denominator = w//gcd(B, w)*outside(C, H)
            direct = Fraction(S*sum(q**i for i in range(2*d)), 2*s*w)
            assert (numerator, denominator) == (direct.numerator, direct.denominator)
            assert numerator % (R*outside(half(q, 1), C)) == 0
            cases += 1
print("direct reductions:", cases)
```

The expected output is

```text
profiles, order pass, residual pass: 8041 4564 195
direct reductions: 18245
```

These are finite checks of the filters. No search for an odd perfect number and no benchmark of a live agent team is claimed.
