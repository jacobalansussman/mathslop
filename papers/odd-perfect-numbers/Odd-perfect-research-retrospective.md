# Odd perfect numbers · What earned its place?

**Jacob Sussman’s research archive • 25 December 2026**

Of 166 early write-ups, I put 12 in the direct line of the final manuscript and 62 in its broader mathematical background. That makes **74 of 166, or 44.6%**, related to the paper in a meaningful way. Counting each of the 36 topics once instead gives **17 of 36, or 47.2%**. The estimate for the combined share holds up better than the split between direct and supporting work.

[Final manuscript](https://github.com/jacobalansussman/odd-perfect-numbers/blob/891345ebdba70edf10c344b791f16453272ad584/PrimeDivisors.pdf) · [Original synthesis](https://github.com/jacobalansussman/MathSlop/blob/595b68742de61c3e6852fb48f3223505fddafe8a/papers/odd-perfect-numbers/13-Gemini-Synthesis/paper/OddPerfect_Flagship_Paper_2026.pdf) · [Research archive](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/README.md) · [Early corrections](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/SCOPE.md)

## What the percentages mean

| My classification | Write-ups | Share | Topics | Share |
| --- | ---: | ---: | ---: | ---: |
| Direct | 12 | 7.2% | 6 | 16.7% |
| Supporting | 62 | 37.3% | 11 | 30.6% |
| Parked | 71 | 42.8% | 10 | 27.8% |
| Barrier | 13 | 7.8% | 7 | 19.4% |
| Low return | 8 | 4.8% | 2 | 5.6% |
| **Total** | **166** | **100%** | **36** | **100%** |

- **Direct** — A recognizable result, method or precise question appears in the paper.
- **Supporting** — A close precursor or a method used on a related part of the problem. Direct reliance is uncertain.
- **Parked** — A separate or restricted result that I would leave in the archive.
- **Barrier** — A failed shortcut, counterexample or demonstrated limit of a method.
- **Low return** — Work I would substantially shorten if repeating this project.

I used the merged repository version as the comparison copy. I did not independently obtain the upload from the submission portal. I grouped the public archive by the question each write-up addresses. Each item gets one primary role, even if parts of it belong elsewhere. I used manuscript statements, draft text, indexes, corrections and verification reports. Some early PDF classifications rely on the archive descriptions. I did not re-prove each result or assess priority.

The inventory includes all 167 non-README Markdown and PDF files in public folders 01–10 and 12. I counted the [PDF of Majority cycles](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Majority-cycles.pdf) with its corresponding Markdown note. Repeated drafts of an idea still get separate entries in the write-up count. The topic count reduces that bias. Folder 11 contains status reports, and folder 13 is the synthesis itself. Private handoffs, code, build logs and packaging are outside the denominator. The percentages describe the documents and my groupings. They cannot measure labor or compute. Rounding can move the displayed totals slightly.

## What survived the 84-page draft

The [old introduction](https://github.com/jacobalansussman/MathSlop/blob/595b68742de61c3e6852fb48f3223505fddafe8a/papers/odd-perfect-numbers/13-Gemini-Synthesis/paper/sections/sec01_intro.tex) presented six theorem families. I compared each with the [final introduction](https://github.com/jacobalansussman/odd-perfect-numbers/blob/891345ebdba70edf10c344b791f16453272ad584/paper/sections/sec01_intro.tex) and corresponding sections. This comparison concerns the central conclusions, independent of the archive count above.

| Family | Assessment | What a reader gets now |
| --- | --- | --- |
| Prime divisors | Retained | [Section 3](https://github.com/jacobalansussman/odd-perfect-numbers/blob/891345ebdba70edf10c344b791f16453272ad584/paper/sections/sec03_five_sixteenths.tex) gives $P^{16}\le K N^5$ with the explicit $abc$ input. The companion project imports that input. |
| Prime graph | Narrowed | [Section 5](https://github.com/jacobalansussman/odd-perfect-numbers/blob/891345ebdba70edf10c344b791f16453272ad584/paper/sections/sec05_cycle_rank.tex) keeps $\omega(N)\le5c-3+3r$. The $34c-20$ bound requires three structural inequalities and a path-length cap. |
| Composite rows | Retained | [Section 6](https://github.com/jacobalansussman/odd-perfect-numbers/blob/891345ebdba70edf10c344b791f16453272ad584/paper/sections/sec06_bounded_branching.tex) keeps the lower bounds of four and three for the two specified exponent families, with unrestricted Euler exponent. |
| Flat cores and ladders | Headline removed | Section 6 gives a boundary identity and stopping test. Applying it needs a positive initial margin and an arithmetic consequence when the bound is crossed. |
| Algebraic curves | Narrowed | [Section 7](https://github.com/jacobalansussman/odd-perfect-numbers/blob/891345ebdba70edf10c344b791f16453272ad584/paper/sections/sec07_algebraic_loci.tex) treats fixed curves, distinguishes the height hypothesis and gives a local disk criterion. I found no general exclusion of all the advertised low-degree balanced curves in the paper. |
| Growing exponents | Narrowed | [Sections 8](https://github.com/jacobalansussman/odd-perfect-numbers/blob/891345ebdba70edf10c344b791f16453272ad584/paper/sections/sec08_bgk_bridge.tex), [9](https://github.com/jacobalansussman/odd-perfect-numbers/blob/891345ebdba70edf10c344b791f16453272ad584/paper/sections/sec09_sieve_barriers.tex) and [10](https://github.com/jacobalansussman/odd-perfect-numbers/blob/891345ebdba70edf10c344b791f16453272ad584/paper/sections/sec10_fourier_tk.tex) give estimates and a sieve criterion. Uniform control of many lengths and repeated valuations remains open. |

**Two of six retained, three narrowed and one removed as a headline.** A narrower theorem can be a substantial result. Some related auxiliary lemmas also remain in the repository.

## What the formal work preserved

I parsed the [archived Lean report](https://github.com/jacobalansussman/MathSlop/blob/595b68742de61c3e6852fb48f3223505fddafe8a/papers/odd-perfect-numbers/13-Gemini-Synthesis/lean/COLAB-AUDIT-RECEIPT.log) and [final main-project axiom table](https://github.com/jacobalansussman/odd-perfect-numbers/blob/891345ebdba70edf10c344b791f16453272ad584/verification/lean-axioms.tsv). All 449 distinct declaration names from the former appear in the latter with the same reported axiom sets, including five that use none. The final report lists 454. The five additions cover the supplier exponent, two graph counts, finite growth and a missing-edge regression test. The multiplier namespaces account for 254 of the 454 entries.

This checks continuity of names and reported dependencies. I did not compare every type or proof term or run Lean again. A formal counting implication can survive intact even when the paper retracts the assertion that every hypothetical odd perfect number satisfies its hypotheses. The [formalization guide](https://github.com/jacobalansussman/odd-perfect-numbers/blob/891345ebdba70edf10c344b791f16453272ad584/paper/sections/appA_lean.tex) describes that distinction.

## Three decisions I would make again

1. **Keep the harmonic-number detour through multiplier transfer.** Replacing the constant in the perfect-number equation by a rational parameter led to a stronger way of controlling a single large prime. That idea paid for the excursion.
2. **Keep the counterexample work.** I recomputed the [two core examples](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/07-Cancellation/Odd-perfect-core-counterexamples.md) from the prime lists using independent integer arithmetic. Both have $Q_0=1$. The seven-prime example gives $R=3$, breaking (6). The 82-prime example gives $R=6{,}109{,}043{,}409{,}398{,}293$, breaking even (8). Both satisfy the cubic denominator target with constant one. They expose the precise fault in the shortcut.
3. **Keep the reductions in [Section 11](https://github.com/jacobalansussman/odd-perfect-numbers/blob/891345ebdba70edf10c344b791f16453272ad584/paper/sections/sec11_open.tex).** The square-numerator condition and the proposed cubic bound with constant $10^{82}$ would each imply nonexistence. A fixed polynomial denominator bound would imply finiteness. Raising a sufficient constant makes the conjecture easier to satisfy. The upper bound itself is open.

## Where I would have stopped earlier

**The auxiliary equation at 11.** The [continued-fraction draft](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/P11-positive-conjugates-2026-12-22-PS16.md) reports ruling out odd inputs through $10^{20000}$. [The subsequent parity argument](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Dyadic-component-cuts-2026-12-22-DC18.md) keeps track of each whole prime-power component and bypasses that branch under the original single-shared-target assumptions. The isolated equation is a distinct problem. I would check first whether the original assumptions supply a simpler obstruction before making an auxiliary search larger.

**Turning counts into size bounds.** One edge of weight $n$ among $n$ other edges of weight one is only $1/(n+1)$ of the edges and carries half of the weight. An increasingly strong count cannot resolve this gap without some bound on the weights. This is the minimum test I would apply to any proposed shortcut of this kind.

**Reporting progress.** The [06:55 correction](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/11-Results/0655.md) retracted two projections made 50 minutes earlier. In a separate [intermediate project report](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/11-Results/README.md), 29 modules were listed as compiled and 128 as staged. I would keep the corrections, build receipts and counterexamples, and drop repeated announcements before the mathematical scope is clear. These reports sit outside the percentages.

## The underlying 36 topics

Each source link below is one counted write-up. The labels are shortened for readability. A paper can contain both useful and obsolete results.

### Direct · 12 write-ups across 6 topics

**1. Deletion and the denominator**

Sections 2 and 11 keep the deletion identity and the denominator test. The allowed constant and the choice of deleted component changed.

[Denominators](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/04-Denominators/Odd-perfect-denominators.pdf) · [Minimum deletion](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/04-Denominators/Odd-perfect-minimum-deletion.md)

**2. Prime multiplier**

Section 3 uses multiplier transfer to prove the 5/16 exponent with an explicit abc input. This is the clearest direct return from the harmonic-number work.

[Multiplier transfer](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/05-Harmonic/Odd-perfect-multiplier-transfer.md)

**3. Supply equations, cuts and conductance**

Section 2 develops the same accounting of how many copies of each prime cross a cut. I credit the identities and the conductance method. The conjectural lower bounds still need proof.

[Cut conductance bridge](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Cut-conductance-bridge-2026-12-21.md) · [Euler free cut duality](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Euler-free-cut-duality-2026-12-21.md) · [Exact cut denominators FM33](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Exact-cut-denominators-2026-12-23-FM33.md) · [Shared supply SF5](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Shared-supply-2026-12-21-SF5.md)

**4. Square numerator and higher exponents**

Section 11 and Appendix D keep the square condition, minimum regular component and exponent sum. The paper uses the bound $A<13^{\max(8,E)}$.

[Linked primes and deletions LP2](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Linked-primes-and-deletions-2026-12-21-LP2.md) · [Square numerators and Euler returns SN3](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Square-numerators-and-Euler-returns-2026-12-21-SN3.md) · [Square numerators ASN1](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Square-numerators-2026-12-23-ASN1.md)

**5. Prime graph**

Sections 4–5 retain the degree-two paths and cycle-rank question. The old numerical bound is not what I am counting as retained.

[Prime graph](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/prime-graph/Prime-graph.pdf)

**6. Composite rows**

Section 6 strengthens the count for restricted regular exponents. A prime square counts as composite even when its prime support has size one.

[Branching](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/three-blockages/Branching.md)

### Supporting · 62 write-ups across 11 topics

**7. Four size cuts and weight estimates**

The original four-cut argument separated repeated factors and exceptional arrows. Section 8 uses a related accounting step for reciprocal weights. The hypotheses and error terms differ.

[Transfer](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/three-blockages/Transfer.md)

**8. Largest factor and radical methods**

These studies of individual suppliers, largest factors and radicals anticipate Section 3. The earlier 20/61 bound used a different abc input.

[Abc](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/03-Structure/Odd-perfect-abc.pdf) · [Large exponents](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/03-Structure/Odd-perfect-large-exponents.pdf) · [Largest extension](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/03-Structure/Odd-perfect-largest-extension.pdf) · [Largest](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/03-Structure/Odd-perfect-largest.pdf) · [Local balance](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/03-Structure/Odd-perfect-local-balance.pdf) · [Radical](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/03-Structure/Odd-perfect-radical.pdf)

**9. Deletion variants and restricted components**

These versions explored which component to delete and the size comparison it forces. Section 11 ultimately uses the smallest regular component.

[Eighth power](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/04-Denominators/Odd-perfect-eighth-power.md) · [Quintic reduction](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/04-Denominators/Odd-perfect-quintic-reduction.md) · [Gemini followup](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/08-Components/Odd-perfect-Gemini-followup.md) · [Quadratic components](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/08-Components/Odd-perfect-quadratic-components.md) · [Smallest component](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/08-Components/Odd-perfect-smallest-component.md)

**10. Harmonic prime bounds**

The square criterion led to a more general multiplier identity. The application to odd perfect numbers survived independently of the full Ore question.

[Harmonic prime bounds](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/05-Harmonic/Harmonic-prime-bounds.pdf) · [Odd harmonic prime factors](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/05-Harmonic/Odd-harmonic-prime-factors.pdf)

**11. Height estimates and exceptional curves**

The recurring problem was how to control the points outside the range of a height inequality. Section 7 proves finiteness on a fixed curve under its stated conditions and isolates the uniformity problem.

[Vojta denominator](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/06-Overlap/Odd-perfect-Vojta-denominator.md) · [Component bridge](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/06-Overlap/Odd-perfect-component-bridge.md) · [Spectral overlap](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/06-Overlap/Odd-perfect-spectral-overlap.md) · [Exceptional set degree](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/09-Related/Exceptional-set-degree.pdf) · [Pell transfers](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Pell-transfers-2026-12-21.md) · [Loci](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/three-blockages/Loci.md)

**12. Overlap and repeated factors**

These notes distinguish repeated contributions by one source from several sources sharing a target. That distinction matters to the valuation equations and to Sections 8–9. I found no need to credit all their individual inequalities to the paper.

[Prime overlap](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/04-Denominators/Odd-perfect-prime-overlap.pdf) · [Balanced targets](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/06-Overlap/Odd-perfect-balanced-targets.md) · [Collective overlap](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/06-Overlap/Odd-perfect-collective-overlap.md) · [Disjoint triples](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/06-Overlap/Odd-perfect-disjoint-triples.md) · [Overlap paths](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/06-Overlap/Odd-perfect-overlap-paths.md) · [Shared targets](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/06-Overlap/Odd-perfect-shared-targets.md) · [Weighted overlap](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/06-Overlap/Odd-perfect-weighted-overlap.md) · [Prime networks and shared residues](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/09-Related/Prime-networks-and-shared-residues.pdf) · [When shared primes count once](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/09-Related/When-shared-primes-count-once.pdf) · [Cyclotomic pairs](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Cyclotomic-pairs-2026-12-21.md) · [Many receipts](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Many-receipts-2026-12-21.md) · [Pair contraction](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Pair-contraction-2026-12-21.md) · [Return loss](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Return-loss-2026-12-21.md) · [Two layer feedback](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Two-layer-feedback-2026-12-21.md)

**13. Cancellation networks**

The early graphs capture shared factors and boundary loss under restrictions. The final formulation uses all the valuations simultaneously.

[Boundary charging](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/07-Cancellation/Odd-perfect-boundary-charging.md) · [Component valuation descent](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/07-Cancellation/Odd-perfect-component-valuation-descent.md) · [Empty two core](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/07-Cancellation/Odd-perfect-empty-two-core.md) · [Mutual cancellation cycles](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/07-Cancellation/Odd-perfect-mutual-cancellation-cycles.md) · [Squarefree cancellation network](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/07-Cancellation/Odd-perfect-squarefree-cancellation-network.md) · [Cancellation core](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Cancellation-core-2026-12-21.md)

**14. Reversals, majorities and returns**

These ask which local return configurations can occur. Sections 4–5 use reciprocal arrows and path constraints, with different hypotheses from a majority cycle.

[Complementary factor descent](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Complementary-factor-descent-2026-12-21.md) · [Immediate reversals](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Immediate-reversals-2026-12-21.md) · [Majority cycles](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Majority-cycles-2026-12-21.md) · [Reciprocal reflections](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Reciprocal-reflections-2026-12-21.md) · [Rotated walks](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Rotated-walks-2026-12-21.md) · [Square part three step](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Square-part-three-step-2026-12-21.md) · [Full transfer cofactor pressure](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Full-transfer-cofactor-pressure-2026-12-21.md) · [Pell chain reciprocity FM42](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Pell-chain-reciprocity-2026-12-23-FM42.md) · [Reciprocal cycle capacity FM41](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Reciprocal-cycle-capacity-2026-12-23-FM41.md) · [Two step returns FM47](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Two-step-returns-2026-12-23-FM47.md)

**15. Concentration of higher exponents**

These attack the missing control of exceptional primes and many small payments across successive rows. Conjecture 11.4 still requires a uniform bound.

[Exceptional prime payments ASN3](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Exceptional-prime-payments-2026-12-23-ASN3.md) · [Exponent concentration ASN2](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Exponent-concentration-2026-12-23-ASN2.md) · [Shared generations ASN5](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Shared-generations-2026-12-23-ASN5.md) · [Shared targets ASN4](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Shared-targets-2026-12-23-ASN4.md)

**16. One-way links and branching**

The support bounds and finite tests use different ways of limiting reciprocal traffic. Sections 5–7 retain the distinction between one-way and reciprocal edges.

[Mixed branching FM51](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Mixed-branching-2026-12-23-FM51.md) · [One arrow sieve FM50](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/One-arrow-sieve-2026-12-23-FM50.md) · [One way links FM49](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/One-way-links-2026-12-23-FM49.md) · [Shared prime paths FM52](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Shared-prime-paths-2026-12-23-FM52.md) · [Two reciprocal returns FM48](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Two-reciprocal-returns-2026-12-23-FM48.md)

**17. Subgroup counts and progression arguments**

The conditional model calculations locate the need for distribution estimates. The final sieve in Sections 8–10 has different hypotheses and leaves the required estimates open.

[Progressions](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/prime-progressions/Progressions.md) · [Spectra](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/prime-progressions/Spectra.md) · [Sieve](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/two-obstructions/Sieve.md)

### Parked · 71 write-ups across 10 topics

**18. Least-prime sieves**

Bounds with explicit least-prime assumptions and the restricted sieve tail are separable results. Their conclusions do not cover all possible least primes.

[Growing cutoff](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/01-Sieve/Odd-perfect-growing-cutoff.pdf) · [Next steps](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/01-Sieve/Odd-perfect-next-steps.pdf) · [Numbers](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/01-Sieve/Odd-perfect-numbers.pdf) · [Sieve audit](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/01-Sieve/Odd-perfect-sieve-audit.pdf) · [Sieve tail](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/three-blockages/Sieve-tail.md)

**19. Factor counts, averages and parity tests**

These study other necessary conditions. I found no particular count or average from this group required by the final principal statements.

[Divisor count](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/02-Factors/Odd-perfect-divisor-count.pdf) · [Equality](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/02-Factors/Odd-perfect-equality.pdf) · [Exception counts](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/02-Factors/Odd-perfect-exception-counts.pdf) · [Excess exponents](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/02-Factors/Odd-perfect-excess-exponents.pdf) · [Factor counts](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/02-Factors/Odd-perfect-factor-counts.pdf) · [Large factors](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/02-Factors/Odd-perfect-large-factors.pdf) · [Prime squares](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/02-Factors/Odd-perfect-prime-squares.pdf) · [Special prime](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/02-Factors/Odd-perfect-special-prime.pdf) · [With three](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/02-Factors/Odd-perfect-with-three.pdf) · [Without three](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/02-Factors/Odd-perfect-without-three.pdf) · [Finite averages](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/03-Structure/Odd-perfect-finite-averages.pdf) · [Perfect numbers and parity checks](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/09-Related/Perfect-numbers-and-parity-checks.pdf)

**20. Harmonic integers as an independent problem**

These pursue Ore’s problem or special families of harmonic squares. They go beyond what the multiplier application needs.

[Odd harmonic prior art](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/05-Harmonic/Odd-harmonic-prior-art.pdf) · [Closure gap](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/05-Harmonic/Odd-perfect-closure-gap.md) · [Deficient divisor](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/05-Harmonic/Odd-perfect-deficient-divisor.md) · [Forced components](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/05-Harmonic/Odd-perfect-forced-components.md) · [Harmonic squares](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/05-Harmonic/Odd-perfect-harmonic-squares.pdf) · [Joint sieve](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/05-Harmonic/Odd-perfect-joint-sieve.md)

**21. Finite thresholds and exceptional small primes**

The calculations impose restrictions on certain exponent patterns, supports or ranges. Removing the cutoff would take another argument.

[Three lengths](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/08-Components/Odd-perfect-three-lengths.md) · [Active primes](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Active-primes-2026-12-21-0700.md) · [Boundary mass](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Boundary-mass-2026-12-21.md) · [Escape depth](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Escape-depth-2026-12-21.md) · [Joint weights](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Joint-weights-2026-12-21.md) · [Large exceptions](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Large-exceptions-2026-12-21-0600.md) · [Large output](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Large-output-2026-12-21.md) · [Rough prime links](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Rough-prime-links-2026-12-21-0500.md) · [Six higher bases](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Six-higher-bases-2026-12-21-0300.md) · [Split mass](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Split-mass-2026-12-21-0200.md) · [Split sieve](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Split-sieve-2026-12-21-0400.md) · [Terminal gaps](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Terminal-gaps-2026-12-21.md) · [Two obstructions](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Two-obstructions-2026-12-21-0103.md)

**22. One shared target and the Euler row**

The complete-component parity argument is particularly useful here. Further restrictions apply to rare supplier configurations and do not carry over automatically to arbitrary shared sets.

[Composite square kernel exponent collapse CK7](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Composite-square-kernel-exponent-collapse-2026-12-22-CK7.md) · [Dyadic component cuts DC18](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Dyadic-component-cuts-2026-12-22-DC18.md) · [Euler split ES20](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Euler-split-2026-12-22-ES20.md) · [Joint returns JR40](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Joint-returns-2026-12-21-JR40.md) · [Leaf spacing LS19](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Leaf-spacing-2026-12-22-LS19.md) · [No single Euler root ER5](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/No-single-Euler-root-2026-12-21-ER5.md) · [Paired layers UL21](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Paired-layers-2026-12-22-UL21.md) · [Reciprocity cuts RC22](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Reciprocity-cuts-2026-12-22-RC22.md) · [Single regular root forces Euler exponent one SR6](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Single-regular-root-forces-Euler-exponent-one-2026-12-22-SR6.md)

**23. Individual cyclotomic cases**

Separate advances for 3, 5 and 7 depend on their equations and, in places, on external arithmetic input. I would preserve them as case studies.

[Rank zero quotient collapses 3 power exponents EQ8](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Rank-zero-quotient-collapses-3-power-exponents-2026-12-22-EQ8.md) · [Residual capacity root forcing RF9](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Residual-capacity-root-forcing-2026-12-22-RF9.md) · [Square numerator P5 elliptic collapse ES10](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Square-numerator-P5-elliptic-collapse-2026-12-22-ES10.md) · [Square numerator P7 rank zero quotient EQ11](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Square-numerator-P7-rank-zero-quotient-2026-12-22-EQ11.md)

**24. Shared Fermat primes and cancellation slack**

The bounded-slack argument has a meaningful restricted target. The need to bound that slack for all odd perfect numbers remains. These drafts deserve their own assessment.

[Cancellation network CN25](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Cancellation-network-2026-12-22-CN25.md) · [Canonical Fermat suppliers FM29](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Canonical-Fermat-suppliers-2026-12-22-FM29.md) · [Canonical core abundancy FM31](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Canonical-core-abundancy-2026-12-22-FM31.md) · [Collision signatures FM34](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Collision-signatures-2026-12-23-FM34.md) · [Fermat capacity FC23](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Fermat-capacity-2026-12-22-FC23.md) · [Fermat packet matching FM28](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Fermat-packet-matching-2026-12-22-FM28.md) · [Fermat returns FR26](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Fermat-returns-2026-12-22-FR26.md) · [Fermat type separation FM32](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Fermat-type-separation-2026-12-22-FM32.md) · [Fixed slack finiteness FS27](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Fixed-slack-finiteness-2026-12-22-FS27.md) · [Odd collision DAG FM35](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Odd-collision-DAG-2026-12-23-FM35.md) · [Strict capacity SC24](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Strict-capacity-2026-12-22-SC24.md) · [Triangular Fermat mergers FM30](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Triangular-Fermat-mergers-2026-12-22-FM30.md)

**25. Pell equations at the end of a chain**

The arithmetic restrictions are specific to the chosen terminal equation. I found no use of that analysis in the final manuscript.

[Cofactor contraction and height barrier FM40](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Cofactor-contraction-and-height-barrier-2026-12-23-FM40.md) · [Half index square bridge FM38](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Half-index-square-bridge-2026-12-23-FM38.md) · [Nagell collapse prime index terminal FM37](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Nagell-collapse-prime-index-terminal-2026-12-23-FM37.md)

**26. Cyclotomic orders and square blocks**

Order and boundary estimates for selected prime sets do not yet force the required contradiction once other rows are restored.

[Exponent spectrum escape](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Exponent-spectrum-escape-2026-12-21.md) · [Exponential port cut FM43](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Exponential-port-cut-2026-12-23-FM43.md) · [Square cut FM45](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Square-cut-2026-12-23-FM45.md) · [Two sided square charges FM46](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Two-sided-square-charges-2026-12-23-FM46.md)

**27. Divisor-sum dynamics and rare return patterns**

The Collatz-style formulation and the work with exactly one one-way link are independent restricted projects. Their conclusions rest on added conditions.

[Two steps](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/arithmetic-dynamics/Two-steps.pdf) · [Overlap](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/cycle-overlap/Overlap.pdf) · [Returns](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/high-returns/Returns.pdf)

### Barrier · 13 write-ups across 7 topics

**28. Uniform shortcuts and the harmonic criterion**

These identify failed shortcuts involving exceptional sets or the reduced numerator. The searches also illustrate how sparse a potential exception can be.

[Denominator forest](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/04-Denominators/Odd-perfect-denominator-forest.md) · [Square residues](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/05-Harmonic/Odd-perfect-square-residues.md)

**29. Core-product estimates**

The correction gives explicit seven- and 82-prime examples to the proposed auxiliary bounds. The main cubic conjecture survives both.

[Core counterexamples](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/07-Cancellation/Odd-perfect-core-counterexamples.md) · [Core product reduction](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/07-Cancellation/Odd-perfect-core-product-reduction.md)

**30. Expecting rank zero for every pair**

The elliptic curve test gives a positive-rank obstruction under an explicit condition. A rank-zero approach needs independent restrictions on the parameters.

[Quadratic rank test](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Quadratic-rank-test-2026-12-21.md)

**31. Local lifts and the freedom of outside factors**

Finite lists of residue conditions can be reproduced by allowing outside primes to vary. A single integer need only realize one assignment.

[Recursive exterior](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Recursive-exterior-2026-12-21.md) · [Split return lifts](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Split-return-lifts-2026-12-21.md)

**32. Pointwise fan-out and valuation caps**

The local constructions defeat a uniform cap from those local data alone. An argument for perfect numbers could still exploit the rest of the network.

[Cyclotomic fanout barrier FM44](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Cyclotomic-fanout-barrier-2026-12-23-FM44.md) · [Order lift obstruction](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Order-lift-obstruction-2026-12-21.md)

**33. Pell shifts and fixed congruences**

Recurrence defeats the stated fixed congruence tests, and changing the sign in a gcd does not uniformly eliminate a large overlap.

[Pell shift tensor FM39](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Pell-shift-tensor-2026-12-23-FM39.md) · [Pell terminal congruence blindness FM36](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Pell-terminal-congruence-blindness-2026-12-23-FM36.md)

**34. Abstract graph tests**

Countermodels survive the specified parity or height tests. They do not satisfy all of the prime arithmetic.

[Two boundary blocks and parity cuts TB4](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Two-boundary-blocks-and-parity-cuts-2026-12-21-TB4.md) · [Trees](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/two-obstructions/Trees.md)

### Low return · 8 write-ups across 2 topics

**35. The long detour through the auxiliary equation at 11**

I would compress these six investigations into one short note for the OPN project. DC18 bypasses this branch under its forest hypotheses by retaining complete child components. The auxiliary equation has independent interest.

[P11 cyclic quintic square descent CQ13](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/P11-cyclic-quintic-square-descent-2026-12-22-CQ13.md) · [P11 discriminant resultant pressure conservation DR15](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/P11-discriminant-resultant-pressure-conservation-2026-12-22-DR15.md) · [P11 joint residues JR17](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/P11-joint-residues-2026-12-22-JR17.md) · [P11 positive conjugates PS16](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/P11-positive-conjugates-2026-12-22-PS16.md) · [P11 six channel trace compression TR14](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/P11-six-channel-trace-compression-2026-12-22-TR14.md) · [Square numerator P11 Gauss descent GD12](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/12-Cancellation/Square-numerator-P11-Gauss-descent-2026-12-22-GD12.md)

**36. Counting distinguishable return maps**

The model distinguishes many different perturbations. A perfect number would only need one compatible assignment. I see no role for the number of distinguishable perturbations in the final proof.

[Observing perfection](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Observing-perfection-2026-12-21.md) · [Order of return maps](https://github.com/jacobalansussman/MathSlop/blob/b75b538af7e91d3a2e2e1cd6a38d496ce0237561/papers/odd-perfect-numbers/10-Cycles/Order-of-return-maps-2026-12-21.md)
