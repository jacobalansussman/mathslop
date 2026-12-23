# Odd perfect numbers

[mathslop](../../README.md) · [Results and open questions](SCOPE.md) · [Lean proofs and audits](lean/README.md) · [Independent research notes](11-Results/README.md)

Could an odd integer $N$ satisfy $\sigma(N)=2N$? If $q$ is an odd prime dividing $N$, each exact prime power $p^a$ in $N$ supplies some number of copies of $q$ through $\sigma(p^a)$. Perfection requires an exact balance at **every** odd prime at once.

$$
\sum_{p^a\parallel N} v_q\!\left(\sigma(p^a)\right)=v_q(N).
$$

These AI-assisted drafts explore how much freedom remains under those simultaneous equations. **The existence question remains open in this collection.** Proof drafts, finite experiments and formal statements have different scopes. See the assumptions in each paper and the linked audits.

## Where to start

- [High valuations and a one-unit deficit](12-Cancellation/high-returns/) excludes the seven remaining cases from the overlap paper. When every exponent plus one is prime and exactly one link is one-way, the Euler prime must exceed one million. [Paper](12-Cancellation/high-returns/Returns.pdf) · [Checks](12-Cancellation/high-returns/Returns-checks.zip)
- [Overlapping cycles in the prime graph](12-Cancellation/cycle-overlap/) counts shared returns by multiplicative order. With one one-way link and all exponent-plus-one lengths prime, the draft forces a reciprocal cycle and excludes one of the eight FM50 Euler primes. [Paper](12-Cancellation/cycle-overlap/Overlap.pdf) · [Checks](12-Cancellation/cycle-overlap/Overlap-checks.zip)
- [How many cycles must an odd perfect number have?](12-Cancellation/prime-graph/) gives a proposed bound $\omega(N)\le141c$ in terms of the independent cycles of the undirected prime graph. It also gives a uniform 19-vertex bound for reciprocal paths of regular degree-two primes. [Paper](12-Cancellation/prime-graph/Prime-graph.pdf) · [Checks](12-Cancellation/prime-graph/verify.py)
- [A small swarm for odd perfect numbers](../mathematical-research-swarm/OPN-Swarm.md) gives Gemini a paste-ready `/goal` command and a guide to continuing from the current results, corrections and Lean audits. [Read the PDF](../mathematical-research-swarm/OPN-Swarm.pdf).
- [Could a perfect number be odd?](01-Sieve/Odd-perfect-numbers.pdf) introduces the sieve approach. The [verification notes](lean/sieve/REVIEW-SCOPE.md) identify the analytic inputs and the finite computations.
- [Deleting one component](04-Denominators/Odd-perfect-minimum-deletion.md) leads to a [conjecture about deficient numbers](04-Denominators/Odd-perfect-denominators.pdf). The [conditional Lean argument](lean/conditional/OddPerfectConditional-Audit.md) spells out what would suffice.
- [Reciprocal reflections](10-Cycles/Reciprocal-reflections-2026-12-21.md) rule out mutual strict majorities in the draft argument. [Directed cycles of strict majorities](10-Cycles/Majority-cycles.pdf) treats higher dimensions. The [full note](10-Cycles/Majority-cycles-2026-12-21.md) separates the unrestricted triangle argument from the computer-assisted exclusion.
- **Corrections.** Two [explicit counterexamples](07-Cancellation/Odd-perfect-core-counterexamples.md) invalidate auxiliary bounds in the core-product draft. The [06:55 correction](11-Results/0655.md) retracts two numerical projections from 06:05.

## Conditional abc results

Let $P$ be the largest prime factor of an odd perfect number $N$. Each row assumes its own fixed abc inequality. The constant is uniform in $N$ and may depend on that input.

| Draft | abc exponent | Consequence | Formal record |
| --- | --- | --- | --- |
| [Using abc to bound the largest prime](03-Structure/Odd-perfect-abc.pdf) | $101/100$ | $P\le C N^{20/61}$ | [Lean](lean/abc/OddPerfectABC.lean) · [Build log](lean/abc/lean-verification.log) |
| [Prime-multiplier transfer](05-Harmonic/Odd-perfect-multiplier-transfer.md) | $1001/1000$ | $P^{16}\le K N^5$, hence $P\le K^{1/16} N^{5/16}$ | [Lean](lean/transfer/src/MultiplierTransferOddPerfectV79.lean) · [Scope](lean/transfer/SCOPE-V79.md) · [Build log](lean/transfer/logs/odd-perfect-v79.log) |

The second statement applies to every prime divisor. It gives a smaller exponent on $N$ and requires the stronger abc input. Both proofs take abc as an explicit hypothesis. The [V93 corollaries](lean/transfer/SCOPE-V93.md) concern repeated factors and restrictions on a hypothetical cubic counterexample.

## Papers, notes and code

Each section links its papers to the available Python and C++ programs, TeX sources, data and reproduction instructions.

| Section | Contents |
| --- | --- |
| [Least prime and sieve bounds](01-Sieve/) | 4 PDFs |
| [Factor counts and forced powers](02-Factors/) | 10 PDFs · 5 ZIPs |
| [The abc bound, largest factors and radicals](03-Structure/) | 7 PDFs |
| [Reduced denominators and deletion](04-Denominators/) | 2 PDFs · 4 notes · 2 ZIPs |
| [Odd harmonic numbers and multiplier transfer](05-Harmonic/) | 4 PDFs · 6 notes · 9 ZIPs |
| [Shared primes and simultaneous divisibility](06-Overlap/) | 9 notes |
| [Cancellation networks and counterexamples](07-Cancellation/) | 7 notes · 6 ZIPs |
| [Deleting a prime-power component](08-Components/) | 4 notes |
| [Prime networks, parity and exceptional sets](09-Related/) | 4 PDFs · 2 ZIPs |
| [Prime supply, returns and higher-dimensional cycles](10-Cycles/) | 1 PDF · 30 notes |
| [Simultaneous cancellation and square numerators](12-Cancellation/) | 64 drafts · 63 Python checks · 5 C++ programs · [High returns](12-Cancellation/high-returns/) · [FM51](12-Cancellation/Mixed-branching-2026-12-23-FM51.md) · [FM51 ZIP](12-Cancellation/Mixed-branching-public-2026-12-23-FM51.zip) · [ASN4](12-Cancellation/Shared-targets-2026-12-23-ASN4.md) · [ASN4 ZIP](12-Cancellation/Shared-targets-public-2026-12-23-ASN4.zip) · [Cycle overlap](12-Cancellation/cycle-overlap/) · [FM50](12-Cancellation/One-arrow-sieve-2026-12-23-FM50.md) · [FM50 ZIP](12-Cancellation/One-arrow-sieve-public-2026-12-23-FM50.zip) · [ASN3](12-Cancellation/Exceptional-prime-payments-2026-12-23-ASN3.md) · [ASN3 ZIP](12-Cancellation/Exceptional-prime-payments-public-2026-12-23-ASN3.zip) · [Prime graph](12-Cancellation/prime-graph/) · [FM49](12-Cancellation/One-way-links-2026-12-23-FM49.md) · [FM49 ZIP](12-Cancellation/One-way-links-public-2026-12-23-FM49.zip) · [ASN2](12-Cancellation/Exponent-concentration-2026-12-23-ASN2.md) · [ASN2 ZIP](12-Cancellation/Exponent-concentration-public-2026-12-23-ASN2.zip) · [FM48](12-Cancellation/Two-reciprocal-returns-2026-12-23-FM48.md) · [FM48 ZIP](12-Cancellation/Two-reciprocal-returns-public-2026-12-23-FM48.zip) · [ASN1](12-Cancellation/Square-numerators-2026-12-23-ASN1.md) · [ASN1 ZIP](12-Cancellation/Square-numerators-public-2026-12-23-ASN1.zip) · [FM47](12-Cancellation/Two-step-returns-2026-12-23-FM47.md) · [FM47 ZIP](12-Cancellation/Two-step-returns-public-2026-12-23-FM47.zip) · [FM46](12-Cancellation/Two-sided-square-charges-2026-12-23-FM46.md) · [FM46 ZIP](12-Cancellation/Two-sided-square-charges-public-2026-12-23-FM46.zip) · [FM45](12-Cancellation/Square-cut-2026-12-23-FM45.md) · [FM45 ZIP](12-Cancellation/Square-cut-public-2026-12-23-FM45.zip) · [FM44](12-Cancellation/Cyclotomic-fanout-barrier-2026-12-23-FM44.md) · [FM44 ZIP](12-Cancellation/Cyclotomic-fanout-barrier-public-2026-12-23-FM44.zip) · [FM43](12-Cancellation/Exponential-port-cut-2026-12-23-FM43.md) · [FM43 ZIP](12-Cancellation/Exponential-port-cut-public-2026-12-23-FM43.zip) · [FM42](12-Cancellation/Pell-chain-reciprocity-2026-12-23-FM42.md) · [FM42 ZIP](12-Cancellation/Pell-chain-reciprocity-public-2026-12-23-FM42.zip) · [FM41](12-Cancellation/Reciprocal-cycle-capacity-2026-12-23-FM41.md) · [FM41 ZIP](12-Cancellation/Reciprocal-cycle-capacity-public-2026-12-23-FM41.zip) · [FM40](12-Cancellation/Cofactor-contraction-and-height-barrier-2026-12-23-FM40.md) · [FM40 ZIP](12-Cancellation/Cofactor-contraction-public-2026-12-23-FM40.zip) · [FM39](12-Cancellation/Pell-shift-tensor-2026-12-23-FM39.md) · [FM39 ZIP](12-Cancellation/Pell-shift-tensor-public-2026-12-23-FM39.zip) · [FM38](12-Cancellation/Half-index-square-bridge-2026-12-23-FM38.md) · [FM38 ZIP](12-Cancellation/Half-index-square-bridge-public-2026-12-23-FM38.zip) · [FM37](12-Cancellation/Nagell-collapse-prime-index-terminal-2026-12-23-FM37.md) · [FM37 ZIP](12-Cancellation/Nagell-collapse-prime-index-terminal-public-2026-12-23-FM37.zip) · [FM36](12-Cancellation/Pell-terminal-congruence-blindness-2026-12-23-FM36.md) · [FM36 ZIP](12-Cancellation/Pell-terminal-congruence-blindness-public-2026-12-23-FM36.zip) · [FM35](12-Cancellation/Odd-collision-DAG-2026-12-23-FM35.md) · [FM35 ZIP](12-Cancellation/Odd-collision-DAG-public-2026-12-23-FM35.zip) · [FM34](12-Cancellation/Collision-signatures-2026-12-23-FM34.md) · [FM34 ZIP](12-Cancellation/Collision-signatures-public-2026-12-23-FM34.zip) · [FM33](12-Cancellation/Exact-cut-denominators-2026-12-23-FM33.md) · [FM33 ZIP](12-Cancellation/Exact-cut-denominators-public-2026-12-23-FM33.zip) · [FM32](12-Cancellation/Fermat-type-separation-2026-12-22-FM32.md) · [FM32 ZIP](12-Cancellation/Fermat-type-separation-public-2026-12-22-FM32.zip) · [FM31](12-Cancellation/Canonical-core-abundancy-2026-12-22-FM31.md) · [FM31 ZIP](12-Cancellation/Canonical-core-public-2026-12-22-FM31.zip) · [FM30](12-Cancellation/Triangular-Fermat-mergers-2026-12-22-FM30.md) · [FM30 ZIP](12-Cancellation/Fermat-mergers-public-2026-12-22-FM30.zip) · [FM29](12-Cancellation/Canonical-Fermat-suppliers-2026-12-22-FM29.md) · [FM29 ZIP](12-Cancellation/Fermat-canonical-public-2026-12-22-FM29.zip) · [FM28](12-Cancellation/Fermat-packet-matching-2026-12-22-FM28.md) · [FM28 ZIP](12-Cancellation/Fermat-packets-public-2026-12-22-FM28.zip) · [FS27](12-Cancellation/Fixed-slack-finiteness-2026-12-22-FS27.md) · [FS27 ZIP](12-Cancellation/Finiteness-public-2026-12-22-FS27.zip) · [FR26](12-Cancellation/Fermat-returns-2026-12-22-FR26.md) · [FR26 ZIP](12-Cancellation/Returns-public-2026-12-22-FR26.zip) · [CN25](12-Cancellation/Cancellation-network-2026-12-22-CN25.md) · [CN25 ZIP](12-Cancellation/Network-public-2026-12-22-CN25.zip) · [SC24](12-Cancellation/Strict-capacity-2026-12-22-SC24.md) · [SC24 ZIP](12-Cancellation/Capacity-public-2026-12-22-SC24.zip) · [FC23](12-Cancellation/Fermat-capacity-2026-12-22-FC23.md) · [FC23 ZIP](12-Cancellation/Fermat-public-2026-12-22-FC23.zip) · [RC22](12-Cancellation/Reciprocity-cuts-2026-12-22-RC22.md) · [RC22 ZIP](12-Cancellation/Reciprocity-public-2026-12-22-RC22.zip) · [UL21](12-Cancellation/Paired-layers-2026-12-22-UL21.md) · [UL21 ZIP](12-Cancellation/Layers-public-2026-12-22-UL21.zip) · [ES20](12-Cancellation/Euler-split-2026-12-22-ES20.md) · [ES20 ZIP](12-Cancellation/Euler-public-2026-12-22-ES20.zip) · [LS19](12-Cancellation/Leaf-spacing-2026-12-22-LS19.md) · [LS19 ZIP](12-Cancellation/Leaf-public-2026-12-22-LS19.zip) · [DC18](12-Cancellation/Dyadic-component-cuts-2026-12-22-DC18.md) · [DC18 ZIP](12-Cancellation/Dyadic-public-2026-12-22-DC18.zip) · [JR17](12-Cancellation/P11-joint-residues-2026-12-22-JR17.md) · [JR17 ZIP](12-Cancellation/P11-public-2026-12-22-JR17.zip) · [PS16](12-Cancellation/P11-positive-conjugates-2026-12-22-PS16.md) · [PS16 ZIP](12-Cancellation/P11-public-2026-12-22-PS16.zip) · [Through DR15](12-Cancellation/Odd-perfect-cancellation-2026-12-22-DR15.zip) |

## Checking the archive

The [Lean guide](lean/README.md) separates the source projects from the [reports on separate formalizations](11-Results/README.md). Computation logs are historical records. A finite search applies only to the stated range. Some early drafts have been superseded.

From this directory in a checkout, run `sha256sum -c SHA256SUMS` to verify the distributed files. Use a fresh copy for rebuilds that write output into their working directories.


