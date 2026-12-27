# Which problems would really test recursive ATG?

**Research selection memo · 26 December 2026 · Jacob A. Sussman**

**First choice — the six-subspace linear rank cone.** Begin with the rank vectors invariant under the twelve rotations and reflections of a hexagon. Ask whether an intersection formed using an earlier intersection gives a constraint missed by every pair of intersections formed directly from the original six inputs. That question turns the value of recursion into a mathematical statement we can try to disprove.

**Best alternative outside linear algebra — the binary triangle network.** The observations have a symmetry that the underlying mechanisms need not share. This is a particularly clean test of whether we can keep track of how possible explanations transform when we compare them.

**Best existing project — the six-party Schmidt-rank inequality.** It already has a test case that defeats a large collection of established inequalities. I kept the exact inequality out of the ten external candidates because the formulation comes from the project's own notes. See the reproducible checks below.

## How the ranking works

The first three columns measure the research method. Rec measures the need to reuse information about earlier interactions. Sym measures the role of symmetry on configurations, maps or choices of witnesses. Limit measures the potential for an explicit theorem showing what a competing method misses. The cutoff is 40/50 on these columns and 80/100 overall.

The next five columns measure significance, feasibility of the **first publishable result**, potential for a reusable lemma, ease of computational or formal verification and publication prospects. A project's full conjecture can be much harder than its initial result. Scores are judgments with several points of uncertainty. They do not estimate acceptance rates or the probability of a proof. The order at 87 favors the stronger method score.

| Rank | Problem | Rec | Sym | Limit | Signif | Feas | Reuse | Check | Pub | Core | Total |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| | Maximum | 20 | 15 | 15 | 15 | 15 | 10 | 5 | 5 | 50 | 100 |
| 1 | Six-subspace linear rank cone | 19 | 14 | 15 | 14 | 10 | 10 | 5 | 5 | 48 | 92 |
| 2 | Symmetric binary triangle | 18 | 15 | 14 | 13 | 11 | 10 | 5 | 5 | 47 | 91 |
| 3 | Normalized Ingleton violation | 19 | 12 | 15 | 14 | 11 | 9 | 5 | 5 | 46 | 90 |
| 4 | Iterated matroid tensor extensions | 20 | 13 | 14 | 14 | 7 | 10 | 4 | 5 | 47 | 87 |
| 5 | Holographic facets and integer maps | 16 | 15 | 14 | 13 | 10 | 9 | 5 | 5 | 45 | 87 |
| 6 | Higher-order LP bounds for linear codes | 18 | 14 | 14 | 15 | 5 | 10 | 4 | 5 | 46 | 85 |
| 7 | Frankl’s union-closed sets conjecture | 18 | 11 | 14 | 15 | 7 | 10 | 4 | 5 | 43 | 84 |
| 8 | Five-dimensional kissing number | 15 | 14 | 13 | 14 | 8 | 9 | 5 | 5 | 42 | 83 |
| 9 | Shannon capacity of the 7-cycle | 18 | 13 | 12 | 14 | 6 | 9 | 5 | 5 | 43 | 82 |
| 10 | Turán’s tetrahedron problem | 15 | 12 | 13 | 15 | 6 | 9 | 5 | 5 | 40 | 80 |
| Reserve | Uncovered cycle inducibilities | 16 | 11 | 10 | 13 | 8 | 9 | 5 | 5 | 37 | 77 |
| Reserve | Packing density of 2413 | 13 | 11 | 11 | 11 | 9 | 8 | 5 | 4 | 35 | 72 |
| Reserve | Full six-region holographic catalogue | 13 | 14 | 9 | 14 | 4 | 8 | 5 | 5 | 36 | 72 |
| Prior | Six-party Schmidt-rank inequality H | 18 | 14 | 15 | 13 | 10 | 10 | 5 | 5 | 47 | 90 |

**Sensitivity.** Doubling just the feasibility weight or just the symmetry weight puts the top two in a tie for first. Doubling just recursion or just the limitations criterion leaves the six-subspace problem first. The tetrahedron is exactly at both cutoffs. The best reason to begin with the top three is the availability of concrete competing proofs or relaxations to test.

**Scope.** The search used more than 140 distinct queries represented in returned records across ordinary web and full-text scholarly search. It covered linear ranks and matroids, entropy inequalities, causal networks, entanglement, graph limits, hypergraphs, permutation patterns, set systems, coding theory, spherical geometry and graph capacity. I checked recent versions, project pages, certificate repositories and counterclaims where available. Search hits included mirrors, overlaps and irrelevant results. This is a targeted review, not a count of independent papers. An open designation means I found no resolution of the stated target by the cutoff. I did not referee the cited papers or rerun third-party proof archives. Recent preprints, personal research logs and live record tables are identified where they materially affect the decision.

The underlying problems come from the literature. Several narrower experiments below are proposals for this project. The age preference applies principally to the fuller problem. The exact triangle boundary, polymatroid question and facet question are unusually good fits despite their recent formulations.

## 1. Are finitely many inequalities enough for six subspaces?

**92 points · 48 for the method · best first project**

For six subspaces, set $h(S)=\dim(\sum_{i\in S}V_i)$. Take the closed conic hull of all these vectors over all fields. Is it polyhedral? Specify the field class before comparing any results. A fixed-field cone can differ from the all-fields cone.

**What is known.** Five variables admit a finite description. Dougherty reported over a billion distinct sharp six-variable inequalities when relabelings are counted. Later nonpolyhedrality results for larger numbers of variables leave the six-variable case unresolved in the sources reviewed. A December working log reports examples on the dihedral and two-triple symmetry slices that survive single-intersection tests and fail when two intersections are tested jointly. The log qualifies some enumeration claims. The reported separation needs independent replay. Prior work also shows that common information can miss tensor-derived inequalities in general.

**Test.** Let $V_A=\sum_{i\in A} V_i$. A common-information auxiliary for a pair is $Z=V_A\cap V_B$. Compare tests that introduce two distinct auxiliaries from the original six spaces with tests in which the second may use the first. For a fair comparison, impose the same original rank constraints in both and use a joint extension for each pair of auxiliaries. Fix the dihedral action on the six original labels, and carry it along on the test labels.

**First paper.** Exhibit one rational rank candidate satisfying every parallel pair test in this model that has no extension for a specific nested test. Supply exact feasibility witnesses and a dual infeasibility certificate. A stronger result would classify the dihedral slice by also realizing all rays or proving a family of new supporting inequalities. A finite outer approximation alone cannot prove that a cone is nonpolyhedral.

**What could go wrong.** A negative result for a narrow test family can merely rediscover a known implication. Check all relabelings, variable groupings and relevant tensor-extension inequalities before claiming novelty. If two auxiliaries collapse to the same constraints in both tests, that is useful evidence against this particular route.

**Reading.** [Dougherty, Freiling and Zeger](https://arxiv.org/abs/0910.0284) · [Dougherty's six-variable computations](https://doi.org/10.1109/ISIT.2014.6875348) · [Sun on larger cones](https://arxiv.org/abs/2612.07556) · [Li, Liu and Chen on symmetric entropy regions](https://arxiv.org/abs/2404.18656) · [December working log and audit](https://www.gokhanmergen.com/agentic-information-theory/problems/linear-rank-entropy-region-n6.html) · [Tensor extensions, §7](https://arxiv.org/pdf/2507.10709).

## 2. What is the exact classical boundary of the symmetric binary triangle?

**91 points · 47 for the method · best independent application**

Three parties each observe two of three independent pairwise sources and output one bit without receiving an input. Which permutation-invariant joint distributions can result? For outputs in $\{-1,1\}$ the three coordinates are the common mean $E_1$, common pair moment $E_2$ and triple moment $E_3$.

**What is known.** Da Silva, Pozas-Kerstjens and Parisio conjecture a boundary given by their equation (4) and its output relabeling. Parts are established. Inflation, which tests whether observations fit into a consistent system of replicated sources, converges in general. Specific small replications can miss a contradiction visible on a larger network. A symmetric observed law can require asymmetric sources. The existence of quantum nonlocality in the binary triangle is a separate question with a recent affirmative result.

**Test.** Start on $E_1=0$ and then $E_3=0$ within that slice. Compare two specific replication patterns using the same moment constraints on their common subnetworks. Apply the symmetries to the copies and the possible extensions. Requiring the original hidden mechanisms to be identical would discard real solutions.

**First paper.** Prove a sharp interval or curved segment by matching an explicit local construction to a rigorous upper bound, or give a verified counterexample to the proposed boundary. A particularly valuable companion result would give a strict gap between two replication patterns on a whole parameter interval.

**What could go wrong.** An isolated numerical boundary point may come from a missing independence constraint. A larger linear program that converges a bit closer gives weak evidence for a new method.

**Reading.** [Boundary conjecture, Eq. (4) and Appendix C](https://arxiv.org/pdf/2503.16654) · [Inflation convergence](https://arxiv.org/abs/1707.06476) · [Different replication patterns](https://arxiv.org/abs/2305.03745) · [Symmetry counterexample](https://arxiv.org/abs/2502.14950) · [Binary quantum nonlocality](https://arxiv.org/abs/2605.00981).

## 3. How large can a normalized Ingleton violation be?

**90 points · 46 for the method · clearest numerical benchmark**

For four finite random variables with positive joint entropy, maximize
\[
\frac{I(A;B)-I(A;B\mid C)-I(A;B\mid D)-I(C;D)}{H(A,B,C,D)}.
\]

**What is known.** Chang showed that three earlier catalogues and the full extensions of their 213 copy programs give exactly $5/32$, then broke that barrier with $19/124$. A December certificate gives $5/34$. Its review provides three optimal projections for that four-block relaxation and a strengthened bound with equality conditions. A public lower-bound preprint reports a construction above 0.09738. The supremum remains undetermined.

**Test.** Start with the four-block relaxation. Its blocks agree on the four base variables. Build a valid joint experiment sharing selected earlier conditional copies. Check every claimed exchange symmetry at the level of whole tuples. Swapping individual components of a copied tuple need not preserve the joint law. A joint construction is legitimate only if it can be built for every base distribution.

**First paper.** Prove that the stronger program excludes the entire old optimal face and give a rational certificate for a smaller universal constant. The three example optimizers alone need not span the entire face. A stronger paper would classify which overlap patterns can force improvement, even when the separate programs are equally deep.

**What could go wrong.** Better constants are appearing quickly. Isolate the structural statement so it remains useful if a record moves. A feasible entropy table need not come from random variables.

**Reading.** [Foundational copy search](https://arxiv.org/abs/1104.3602) · [Chang](https://arxiv.org/abs/2610.05168) · [December certificate](https://github.com/OpenRSI-Foundation/physics-commons/issues/1438) · [Review and matching feasible points](https://github.com/OpenRSI-Foundation/physics-commons/issues/1675) · [Lower-bound construction](https://sr123.github.io/conditional-parity-hashing/).

## 4. Does surviving all polymatroid tensor tests imply approximate representability?

**87 points · 47 for the method · strongest literal use of unbounded recursion**

Bérczi and coauthors ask in §8, Question 5(c), whether $\mathrm{LimSRep}=\mathrm{UTens}$ for connected matroids. Start with a matroid rank function. At every step, allow a polymatroid tensor product with the rank-two uniform matroid on three elements, $U_{2,3}$. Does feasibility at every finite depth force approximation by normalized representable polymatroids over possibly varying skew fields?

**What is known.** One inclusion holds. The superficially similar theorem in which all intermediate products must be matroids is already proved. The paper also derives rank information beyond common-information extensions. This makes ordinary tensoring a serious existing competitor.

**Test.** Compare how two histories of tensor extensions restrict to the same lower-dimensional faces. Track how permutations of the three new labels change those restrictions. First establish which permutations preserve the extension data. The existence of a tower does not automatically give a symmetric tower of representable objects.

**First paper.** Find a family for which arbitrary finite depth forces a representation by a quantitative reconstruction argument, or prove a growing lower bound on the number of steps needed to exclude a family within the polymatroid version. A true counterexample to equality must survive every depth and provably stay outside the limit class.

**What could go wrong.** A compactness argument may deliver a consistent infinite family of abstract rank functions with no linear realization. That missing implication is the heart of the question.

**Reading.** [Padró on tensor products and common information](https://arxiv.org/abs/2502.06714) · [Bérczi et al., October revision, especially §§4, 5, 7 and 8](https://arxiv.org/pdf/2507.10709).

## 5. Does a holographic entropy facet require rescaling?

**87 points · 45 for the method · strongest test of symmetry breaking**

Can a facet-defining inequality of a holographic entropy cone, with integer coefficients reduced to greatest common divisor one, fail to have an unscaled integer contraction proof? Fix the input domain and coefficient convention. The full Boolean cube and the domain of realizable assignments are distinct.

**What is known.** Valid inequalities admit real contraction maps. Integer maps can fail for general valid inequalities, and some nonfacet examples require very large scaling. A seven-party facet has a reported integer map on the realizable domain while every such map breaks its stabilizer symmetry. The existence of a facet with no integer map at all remains the stronger question.

**Test.** Analyze compatible choices at adjacent input vertices modulo the stabilizer. Preserve the orbit of each possible extension. An invariant fractional average can destroy integrality. Check the stronger realizable-domain obstruction first.

**First paper.** Give an exact real map, a proof excluding all unscaled integer choices and a spanning family of saturating graph entropy vectors proving the facet property. Alternatively, prove an integrality theorem for a nontrivial recursive family of facets, identifying the transition where it fails for a larger class.

**What could go wrong.** Eliminating equivariant solutions leaves asymmetric ones. Finding a valid inequality leaves the facet condition entirely open.

**Reading.** [Real contractions, §9](https://arxiv.org/pdf/2612.19239) · [Unscaled maps and the seven-party example](https://hexagonmath.org/pdf/2611.00252v1) · [Large scaling and open questions, §10](https://hexagonmath.org/pdf/2611.00946v1) · [A recursive construction of facets](https://hexagonmath.org/pdf/2612.01909v1).

## 6. Can a fixed higher level beat the asymptotic Delsarte rate for binary linear codes?

**85 points · 46 for the method · high theoretical payoff**

At a fixed relative minimum distance $0<\delta<1/2$, compare the exponential upper bound at a fixed higher level of the Krawtchouk linear programming hierarchy with its first level, the Delsarte program. Take the appropriate root of the tuple objective before comparing rates.

**What is known.** The hierarchy becomes exact as depth grows with block length. Coregliano and coauthors give a way to lift dual solutions and ask how to improve their value. Salmon's 2026 preprint reports the exact asymptotic rate of the first-level optimization. A finite-length gain or a fixed absolute distance result does not establish an improved exponent at fixed relative distance.

**Test.** Begin with two- and three-word configurations. Track coordinate permutations, admissible changes of basis among chosen words and how the resulting joint types project to the same one-word profile. Test an optimizer for those simultaneous extensions.

**First paper.** Either obtain a strict exponential improvement on an interval or show that a well-defined range of higher-level tests cannot improve the first-level exponent. The latter would reveal how much recursion a successful proof must use in that hierarchy.

**What could go wrong.** Losing even a subexponential factor can make an impressive finite gain disappear in the rate. First check the exact normalization and the admissible group action for the chosen program.

**Reading.** [The complete hierarchy](https://arxiv.org/abs/2112.09221) · [Exact completeness](https://arxiv.org/abs/2211.01248) · [Higher-level dual constructions, final section](https://arxiv.org/pdf/2501.04854) · [Asymptotic Delsarte rate](https://arxiv.org/abs/2610.21263) · [A different fixed-distance improvement](https://arxiv.org/abs/2612.34344).

## 7. Frankl's union-closed sets conjecture

**84 points · 43 for the method · most accessible statement**

Must some element belong to at least half the members of every finite union-closed family with nonempty union?

**What is known.** An entropy certificate working one coordinate at a time under specified product-law hypotheses has a reported ceiling near 0.383099. Multi-coordinate resampling has already surpassed it. A public record table lists a provisional lower bound above 0.4042, well short of one half. The exact record should be checked again before a submission.

**Test.** Draw several decompositions of the same union, keep the shared labels and ask which conditional distributions can coexist across all overlaps. Use permutations of the decompositions subject to their common conditioning data. Determine whether another layer of conditioning gives information absent from the existing multi-copy model.

**First paper.** Prove a limitation for a precisely defined modern multi-copy certificate class, then break it with compatible resampling across two levels. A clean uniform gain matters more here than a few last-digit improvements.

**What could go wrong.** Contemporary proofs already use dependent couplings. Reproducing what they do under a new vocabulary would leave the methodological question unanswered.

**Reading.** [Single-coordinate ceiling and code](https://github.com/moffatstudio/union-closed-constant) · [Global couplings](https://arxiv.org/abs/2609.08291) · [Coupled resampling](https://hexagonmath.org/pdf/2612.01607v1) · [Record table and verification status](https://teorth.github.io/optimizationproblems/constants/6a.html).

## 8. Is the five-dimensional kissing number 40?

**83 points · 42 for the method · best geometric experiment**

How many points on the unit sphere in five-dimensional Euclidean space can have all pairwise inner products at most $1/2$?

**What is known.** Constructions give 40. A recent preprint gives a rational certificate for at most 43 and proves that a point can have at most 14 exact contacts. A separate report gives a lower bound on the value of one particular degree-(12,12) relaxation. Its limitation is specific to that truncation. It cannot be transferred to all degrees or all second-level relaxations.

**Test.** Restrict to the sphere around each contact, then compare two such neighborhoods on their common contacts. Orthogonal transformations fixing a root or a root pair act on different spaces. Identify which local Gram data require a common global Gram matrix of rank at most five.

**First paper.** Exclude 43 with an exact global compatibility argument, or establish a structural restriction on any hypothetical configuration above 40 that also rules out a sharp optimum of a named relaxation.

**What could go wrong.** A large code can have slack contacts. An argument about exact contacts needs a separate reason why enough contacts must occur, or it must control near contacts. Several nonisometric 40-point configurations exist.

**Reading.** [Five- and seven-dimensional proof, Theorem 1.1 and contact bound](https://hexagonmath.org/pdf/2611.00376v1) · [Revised account](https://aixiv.online/pdf/2611.00695v2) · [Specific low-degree limitation](https://doi.org/10.5281/zenodo.25460068).

## 9. Shannon capacity of the seven-cycle

**82 points · 43 for the method · high risk, substantial upside**

Determine $\Theta(C_7)=\sup_n\alpha(C_7^{\boxtimes n})^{1/n}$. A strict improvement over the Lovász upper bound, about 3.3177, would already be a major result. Recursive constructions exceed 3.2588.

**What is known.** Recent lower bounds use heterogeneous choices of intermediate codes and structured products. A conic-programming impossibility theorem applies to a particular matrix product property used to propagate upper bounds. Its hypotheses delimit the obstruction.

**Test.** For each partial code, retain residual compatibility among its possible partners when blocks are combined. Coordinate permutations and dihedral relabelings act on the resulting states. Any proposed upper bound must control arbitrary codes at every block length, including those outside the chosen recursion.

**First paper.** Prove a new upper bound valid for all powers, or prove the exact limit of an established recursive construction class and give a genuinely stronger class. The second result would have narrower scope.

**What could go wrong.** Finding a larger independent set improves a lower bound. Restricting a search to a favored family cannot give an upper bound on the full capacity.

**Reading.** [Live table with verification notes](https://teorth.github.io/optimizationproblems/constants/9a.html) · [Gao's recursive construction](https://arxiv.org/abs/2607.27869) · [Heterogeneous recursion](https://arxiv.org/abs/2608.30273) · [Conic product restriction](https://people.ece.cornell.edu/atang/pub/19/optimization_letters_2019.pdf).

## 10. Ordinary Turán density of the tetrahedron

**80 points · 40 for the method · borderline under both thresholds**

Is the limiting maximum edge density of a 3-uniform hypergraph with no complete four-vertex subhypergraph equal to $5/9$?

**What is known.** The uniform-density variant and the broken tetrahedron have separate solutions or recent proof claims. The unrestricted complete tetrahedron remains open in the sources reviewed. Recent seven-vertex techniques have pushed the upper bound below 0.558. The live table distinguishes reviewed work, numerical results and provisional certificates.

**Test.** Each vertex has a link graph recording triples through it. Compare the joint extensions of several rooted link distributions that agree on their shared vertices. Start by asking whether the proposed consistency equations already lie in the span of existing flag products and stationarity constraints.

**First paper.** Find a certified distribution feasible for a specified current program that violates a new valid relation, then use it for a uniform improvement or a structural theorem on near-extremizers. State the exact order, roots and auxiliary constraints of the baseline.

**What could go wrong.** Larger ordinary flag programs may reproduce the relation at little cost. This is the weakest case for needing higher-order symmetry in the ten, despite its considerable mathematical importance.

**Reading.** [Seven-vertex certificate](https://arxiv.org/abs/2609.27495) · [Large flag programs](https://arxiv.org/abs/2610.33850) · [Record table](https://teorth.github.io/optimizationproblems/constants/107a.html) · [Uniform problem](https://arxiv.org/abs/2609.08336).

## Checks on the choice of problem

### How many tests does the first project require?

There are 63 nonempty subsets of six labels. Among unordered pairs of distinct subsets, there are $1,351$ incomparable pairs. Denote such a pair by one test, which requests the intersection of the two corresponding subspace sums. There are $\binom{1351}{2}=911,925$ unordered pairs of distinct tests on the original six variables.

| Permitted relabelings | Rank coordinates | Single tests | Parallel test pairs |
| :--- | ---: | ---: | ---: |
| Identity | 63 | 1,351 | 911,925 |
| Rotations and reflections of a hexagon | 12 | 145 | 77,364 |
| Independent permutations of two labeled triples | 15 | 118 | 34,071 |

These are **counts of orbits**. For a permutation fixing $f$ single tests and interchanging $p$ pairs, the number of fixed unordered pairs is $\binom f2+p$. Average over the group. One representative per orbit is sufficient when testing an invariant base profile with an equivariant family of constraints. The auxiliary witnesses may differ under relabeling. These numbers measure the size of a search before further simplification. The code does not solve those linear programs.

The clean comparison for the first experiment is to let each parallel pair have its own joint extension sharing the same base ranks. Requiring all pairs to coexist in one giant extension would be a different baseline. A nested test must also get two auxiliary variables, with exactly the same outer rank axioms. A counterexample to implication in one direction need not establish containment between the two test classes.

### A separate benchmark from the existing six-party project

[Cohen's five-party preprint](https://arxiv.org/pdf/2612.33726) describes the cone of log Schmidt ranks across cuts using 210 facet inequalities, or equivalently coordinatewise maxima of weighted graph cut functions. The project's draft *Three-by-three.pdf* reduces a proposed six-party description to this test, with $x_S=\log_2 r_S$ and complementary cuts identified:

\[
4x_{ABC}\ \le\ x_{AD}+x_{BC}+x_{EF}+x_{ABE}+x_{ABF}+x_{ACE}+x_{ACF}.
\]

**Reproduction.** Assign 4 to the target cut, 2 to the seven right-hand cuts and 3 to every other nontrivial cut. This is an artificial vector. The two sides are 16 and 14. I used two independent tests of the grouped constraints.

1. Merge any two parties. Across the 15 groupings and all relabelings of Table I, there are 1,700 distinct inequalities. The vector passes all of them.
2. For each grouping and each of its 15 cuts, construct a nonnegative integer weighted graph attaining that coordinate without exceeding the vector on any other cut. The 225 constructions certify membership in all the five-party graph cones directly. For a fixed target, deleting every edge that does not cross it preserves the target and reduces other cuts. This leaves a small enumeration of integer edge weights.

The code also finds fractional-cover dual witnesses for all 62 nonempty proper target subsets. For the six unmerged sites, it finds a graph supporting each of the 30 other cuts. No graph can support the target $ABC$ because every edge crossing that target crosses exactly four right-hand cuts. Such a graph would require $16\le14$. The script repeats both grouped checks and the cover checks on the earlier draft's example, where the two sides are 12 and 10.

**Interpretation.** The exercise confirms an obstruction already present in Proposition 10 of the draft. It does not prove the proposed inequality, produce a tensor violating it, establish priority, or validate the draft's broader reduction. A proof requires another fact about actual tensors, or a genuine tensor counterexample. The drafts *Overlap.pdf*, *Cubic.pdf* and *Lifts.pdf* describe prior methods and special cases to check before attempting an extension.

## Why other attractive targets fell below the line

- **Cycle inducibility.** Two December papers cover sufficiently long cycles. [Li, Liu and Zhang](https://arxiv.org/abs/2612.35147) give a [remark after their main result](https://zga-arxiv.unionpdf.com/pdf/2612.35147) reporting the formula for lengths 7 through 10 and at least one million. [Lu, Zhang and Zhao](https://arxiv.org/abs/2612.32993) independently cover sufficiently large lengths. The remaining interval in a given proof does not identify the exact list of open cases. A direct stability argument seems too plausible to make this a first choice.
- **Packing density of the permutation 2413.** [Earlier flag algebra bounds](https://arxiv.org/abs/1704.02959) and a [recent exact certificate](https://hexagonmath.org/pdf/2612.01059v1) give a clear numerical target. The case for requiring repeated compatibility between higher-order choices is weak.
- **Enumerating the full six-region holographic cone.** The [public catalogue](https://github.com/SergioHC95/Holographic-Entropy-Cone) is partial. A complete enumeration looks much less tractable than a single structural question about facets.
- **Petersen graph blow-ups for the graphs F26 and F47.** A [working paper](https://airr.science/papers/ARR-2026-69CM1MJ5NF87CAZG/versions/v1/) reports a strict limitation for the order-eight relaxation. A [later preprint](https://hexagonmath.org/pdf/2612.04793v1) claims both exact results using a partition and recursion within its classes. This is a particularly useful precedent for how conventional mathematics can already combine recursion with a proof of a method's limitations.
- **Broken tetrahedron and five-party rank cone.** Recent [broken tetrahedron](https://hexagonmath.org/pdf/2612.01018v1) and [five-party](https://arxiv.org/abs/2612.33726) results make them poor choices for claims of first resolution. I excluded the previous sumset and hat projects by design.

## Decision rule for the first month of research

1. **Fix the baseline.** Write down its permitted auxiliaries, symmetries and constraints. Include the strongest relevant published competitors. Freeze the statement before searching for a separation.
2. **Reproduce a known obstruction.** For the six-subspace problem, independently regenerate a reported one-versus-two intersection example. If the claim fails, revise the ranking before using it.
3. **Compare methods at equal cost.** Test both two-auxiliary models. Demand exact rational certificates. Check whether a simpler known inequality already excludes the witness. A strict improvement over a weak comparator can coexist with zero improvement over the literature.
4. **Test whether the method matters.** Remove recursion, then remove the higher-order orbit information separately. Identify what proof statement fails in each case. If only the runtime changes, credit symmetry with computational savings.
5. **Build the paper around the strongest verified claim.** A strict separation for a recognized class, a new sharp inequality, or a complete structural classification can justify a paper. If the new insight survives only in the path of discovery, credit it there.
