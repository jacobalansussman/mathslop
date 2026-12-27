# Referee Report: *Proper hat guessing on book graphs*

**Manuscript:** *Proper hat guessing on book graphs* (Jacob Sussman, December 26, 2026)  
**Target Package:** `/Users/jacobsussman/teamwork_projects/book_hats/BookHats`  
**Recommendation:** **Minor revision**

> **Summary Assessment:** The paper is mathematically sound, the Lean 4 formalization for $k \ge 3$ is complete and kernel-verified under Lean `v4.24.0` / Mathlib `v4.24.0` with zero `sorry` placeholders and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and every computational check and finite table is independently reproduced. There are **zero mathematical errors, counterexamples, or Lean correspondence blockers**. A **Minor revision** is recommended solely to complete pre-release author metadata (ORCID, distribution license, public `\date{}` line, updating `logs/README.md` to reflect the completed pinned Lean 4.24.0 run) and to address a small number of non-blocking expositional, bibliographic, and script-portability details. (Several expositional refinements and publication staging artifacts were already prepared in the subsequent TeX copyedit and `publish/` staging bundles without altering any Lean proof files.)

---

## 1. Executive Summary Across All Review Dimensions

| Dimension | Judgment | Basis |
| --- | --- | --- |
| **Mathematics** | **Sound** | Line-by-line audit of Sections 1–7 and Appendices A–B; stress-testing of edge cases ($k=3$, $d=2$, full-face transfer, two-slice overlaps, $k=2$ averaging). Zero gaps or counterexamples found. |
| **Lean 4 Correspondence** | **Exact match ($k \ge 3$)** | Independent inspection of all 38 `Book` modules, `Audit.lean`, `Replay.lean`, and `CompareGame.lean`. `Book.PaletteWins` and `VisibleGame.Wins` faithfully encode the simultaneous deterministic proper hat game; `complete_inputs` discharges all internal hypotheses without external oracles or project axioms. |
| **Reproducibility** | **Verified** | Full execution of `sh verify.sh integrity`, `sh paper/build.sh`, `sh verify.sh full` (including `lake update`, `lake exe cache get`, `lake build Book`, `Audit.lean`, `Replay.lean`, `CompareGame.lean`), and `sh verify.sh views` (`v4.24.0` and `v4.37.1`). Resolves the previously unverified Lean 4.24.0 / `CompareGame.lean` item in `logs/README.md`. |
| **Independent Computation** | **Verified** | Fresh standalone Python (`fractions.Fraction`) and C++17 checks reproduced every table, scalar margin, polygonal bound ($k=7,8$ exhaustive), `Peak`/`FourLines` certificate, and two-spine counterexample, plus a full 2,612,736-coloring simulation of Zhai's $\mathbb{F}_8$ strategy on $B_{2,6}$. |
| **Novelty & Attribution** | **Significant & well-attributed** | Resolves open problems of Adriaensen et al. (2026) and Zhai (2026, v3) for all $k \ge 3$, characterizes all optimal obstructions (disproving Cartesian-box optimality), and disproves Zhai's Conjecture 9.1 for $n=6,7,8,9$ while cleanly crediting Zhai for the reduction and the 8-color lower bound at $n=6$. |
| **Release Readiness** | **Ready after minor pre-release edits** | All mathematical and formal artifacts are ready; remaining items are pre-release metadata (`submission/metadata.md` checklist, `logs/README.md` update) and optional minor prose/script polish. |

---

## 2. Claim-by-Claim Audit Table

| Manuscript Claim | Scope / Statement | Lean Declaration(s) | Math Verdict | Formal / Computational Verdict |
| --- | --- | --- | --- | --- |
| **Theorem 1.1** | $\forall k \ge 3$, $\exists n_0(k)$ s.t. $\forall n \ge n_0(k)$, $\mathrm{HGP}(B_{k,n}) = C_k = 1 + k^2 + \sum_{j=1}^k j^j$; $C_k$ is an upper bound $\forall n$. | `Book.proper_book`, `Book.book_formula`, `Book.book_value`, `Book.upper`, `VisibleGame.main_result` | **Sound** | **Exact match** (Lean kernel, 0 `sorry`s, standard axioms) |
| **Theorem 1.2 (part 1: sizes)** | $\forall k \ge 3$, every proper deficient minimum-cost set has $|P| = M_k$ and $|\supp P| = k^2$. | `Book.obstruction_lower`, `Book.book_sizes` | **Sound** | **Exact match** |
| **Theorem 1.2 (part 2: shape $\leftrightarrow$)** | Characterization $(A_1 \times \cdots \times A_k) \cup (\{b\} \times S)$ in both directions (`Optimal P ↔ Pattern P`, plus `Nested`). | `Book.book_shape`, `Book.book_nested` | **Sound** | **Exact match** |
| **Theorem 1.2 (part 3: ordinary rigidity)** | Every ordinary deficient set of size $M_k$ ($k \ge 2$) has the recursive cube-and-layer decomposition. | `Book.Iso.nested` | **Sound** | **Exact match** |
| **Corollary 1.3** | No Cartesian box is optimal for $k \ge 3$. | `Book.book_no_box` | **Sound** | **Exact match** |
| **Theorem 1.4 ($n = 6$)** | $\mathrm{HGP}(B_{2,6}) = 8$ (disproving Zhai's conjectured $9$). | Outside Lean (Lemma 7.1 + Zhai [Thm 6.2]) | **Sound** | **Independently verified** (full $7^6$ & $8^6$ enumeration + 2,612,736-coloring simulation) |
| **Theorem 1.4 ($n = 7$)** | $\mathrm{HGP}(B_{2,7}) \le 9$ (disproving Zhai's conjectured $10$). | Outside Lean (Lemma 7.1) | **Sound** | **Independently verified** (exact `Fraction` + partition audit) |
| **Theorem 1.4 ($n = 8$)** | $\mathrm{HGP}(B_{2,8}) \le 10$ (disproving Zhai's conjectured $11$). | Outside Lean (Lemma 7.1) | **Sound** | **Independently verified** (exact `Fraction` + partition audit) |
| **Theorem 1.4 ($n = 9$)** | $\mathrm{HGP}(B_{2,9}) \le 10$ (disproving Zhai's conjectured $11$). | Outside Lean (Lemma 7.1) | **Sound** | **Independently verified** (exact `Fraction` + partition audit) |
| **Proposition 2.1** | Reduction of eventual $\mathrm{HGP}(B_{k,n})$ to $\min \{|P| + |\supp P| : P \text{ proper deficient}\}$. | `Book.obstruct`, `Book.win_eventually`, `Book.cannot_cover`, `Book.can_cover`, `Book.palette_iff` | **Sound** | **Exact match** |
| **Lemma 2.2** | Lev–Rudnev projection lower bound \eqref{eq:lr}, face peeling \eqref{eq:peel}, and cube uniqueness. | `Book.Iso.projection`, `Book.Iso.eq_at`, `Book.Iso.back`, `Book.Iso.minimum`, `Book.Iso.ordinary`, `Book.cube_three`, `Book.dense_full` | **Sound** | **Exact match** (proved constructively inside Lean without external LR theorem) |
| **Proposition 3.1 & Fig. 1** | Proper deficient construction for $k \ge 3$ with $|P|=M_k$, $|\supp P|=k^2$, $\Delta(P)=1$. | `Book.construction`, `Book.exampleFamily`, `Book.paint` | **Sound** | **Exact match** + independently checked for $k=3..7$ |
| **Lemma 3.2** | Criticality, one- and two-slice deletions, overlap bound $v/2 \le u \le v$. | `Book.cut`, `Book.layer_bad`, `Book.overlap`, `Book.pos_test` | **Sound** | **Exact match** |
| **Lemma 3.3** | Residual density $> K - k^{k-2}$ forces $k$ disjoint $k$-label axes ($|\supp P| \ge k^2$). | `Book.dense_colors`, `Book.leftover_axes`, `Book.dense_full`, `Book.dense_disjoint` | **Sound** | **Exact match** |
| **Lemmas 4.1–4.2, Prop. 4.3** | Scalar margins, polygonal majorant $G$, and uniqueness of the small slice for $k \ge 7$. | `Book.Iso.lower_scale`, `upper_scale`, `shift_scale`, `poly_*`, `Book.Iso.frame`, `Book.Frame.thin`, `Book.Frame.pair_bound` | **Sound** | **Exact match** (Lean scales $G$ by $d=k-1$) + verified for $k=7..100$ |
| **Section 5 ($k=3..6$)** | Finite partition, deficit, and majority bounds for $k=3,4,5,6$. | `Book.Three`, `Book.SharpThree`, `Book.FourLines`, `Book.Four`, `Book.Middle`, `Book.Peaks` | **Sound** | **Exact match** (Lean uses affine/interval certificates `329`, `3456`) + independently verified |
| **Lemmas 6.1–6.3** | Strict transfer, forced $M_{k-1}$ small slice, and ordinary rigidity for $k \ge 2$. | `Book.Iso.sharp`, `Book.Iso.strict`, `Book.Iso.layer_exact`, `Book.Iso.nested` | **Sound** | **Exact match** + verified exhaustively for $d=2..5$ |
| **Lemma 7.1** | Two-spine averaging lower bound over balanced page splits. | Outside Lean | **Sound** | **Independently verified** |
| **Appendices A & B** | Direct planar certificates for $k=3$; formalization architecture and theorem audit. | `Book.Three`, `Book.SharpThree`, `Book.Verified` | **Sound** | **Exact match** (minor prose note on `FourLines.lineTest` bound; see Section 8) |

---

## 3. Detailed Answers to Referee Questions (`BookHats/review/GEMINI.md`)

### Question 1: `Book.PaletteWins`, `VisibleGame.Wins`, Quantifier Order, and `complete_inputs`

- **Exact formalization of the proper hat game (`Book/Verified.lean`):**
  ```lean
  def PaletteWins (k n q : ℕ) : Prop :=
    ∃ (page : Fin n → Row k → Fin q) (spine : Row n → Slot k → Fin q),
      ∀ (x : Row k) (y : Row n), valid q x →
        (∀ j, y j < q ∧ ∀ i, x i ≠ y j) →
          (∃ j, (page j x).val = y j) ∨ ∃ i, (spine y (i, hide i x)).val = x i
  ```
  - **Distinct spine colors & proper edge condition:** `valid q x` (`Book/Base.lean`) requires `Function.Injective x ∧ ∀ i, x i < q`, forcing the $k$ clique vertices (spines) to wear pairwise distinct colors in $\{0,\dots,q-1\}$. Page colors `y : Fin n → ℕ` require `∀ j, y j < q ∧ ∀ i, x i ≠ y j`, enforcing $y_j \in \{0,\dots,q-1\}$ and $y_j \neq x_i$ for every spine $i$, while allowing distinct pages $j_1 \neq j_2$ to wear the same color (since pages are an independent set).
  - **Simultaneous deterministic guesses at precisely the neighbors' hats:** Page $j$ applies `page j : Row k → Fin q` to `x` (the full spine vector, which is its exact neighborhood). Spine $i$ applies `spine y : Slot k → Fin q` to `(i, hide i x)`, where `hide i x j := if j = i then 0 else x j`. Because position `i` is always overwritten with `0` regardless of whether `x i = 0` or `x i ≠ 0`, `hide i x` conveys zero information about `x i`, and pairing with `i : Fin k` preserves the identity of the guessing spine.
  - **Legal outputs & quantifier order:** Both `page` and `spine` output `Fin q` (palette-valued guesses). The existential quantifiers `∃ page spine` precede `∀ x y`, so strategies are fixed deterministically before coloring. In `proper_book`, the lower bound is `∃ N, ∀ n ≥ N, PaletteWins k n q` (with `N = T.card` from `win_eventually`, purely existential), while the upper bound `∀ n t, q < t → ¬PaletteWins k n t` holds for *all* `n : ℕ` (including `n = 0`). For `0 < q`, `Book.palette_iff` proves `PaletteWins k n q ↔ Wins k n q` by clamping `ℕ`-valued guesses modulo `q` (which preserves every correct guess on valid inputs).
- **Independent comparison with `VisibleGame.Wins` (`CompareGame.lean`):**
  - `VisibleGame.Wins` defines `spine : (i : Fin k) → (Neighbors i → Fin q) → Colors n q → Fin q` where `Neighbors i := {j : Fin k // j ≠ i}` and `Colors r q := Fin r → Fin q`. Spine `i` literally receives a function on the subtype `j ≠ i`, eliminating the masked-zero encoding completely.
  - `VisibleGame.equivalence (hq : 0 < q) : Book.PaletteWins k n q ↔ Wins k n q` translates bidirectionally via `restore i v` and `bounded hq`, and `VisibleGame.main_result` transfers `Book.proper_book` to `VisibleGame.Wins`. `CompareGame.lean` compiles cleanly under the pinned Lean `v4.24.0` build with axioms `[propext, Classical.choice, Quot.sound]`. (`verify.sh views` checks only `equivalence` and `transfer` up to `-- END OF STANDALONE COMPARISON`, whereas `verify.sh full` checks `VisibleGame.main_result` directly.)
- **Hypotheses & `complete_inputs` (`Book/Verified.lean`):**
  - `complete_inputs : Nonempty Inputs` is constructed unconditionally from proved declarations: `F := proj`, `ordinary := fun d hd => Iso.ordinary d (by omega)`, `four := Iso.four_table`, `Iso.budget5` ($d=4$), `Iso.budget6` ($d=5$), and `budget_of_frames (Iso.frame d (by omega))` ($d \ge 6$). No project axioms, external certificates, or `sorryAx` remain. (Unused exploratory modules such as `Finite.lean`, `Knapsack.lean`, `DP.lean`, `Table.lean`, and `Rigidity.lean` remain cleanly compiled in `Book/` but are not on the critical dependency path of `Verified.lean`.)

### Question 2: Proposition 2.1, Criticality, Slice Deletion, Density, and Figure 1

- **Proposition 2.1:** Both directions are completely sound. Note carefully the distinction between the total projection view count `Book.cost P` ($= L(P) = \sum_{i=1}^k |\pi_i P|$) and the obstruction objective $|P| + |\supp P|$.
  - *Upper bound:* Given proper deficient $P$ with $|P| + |\supp P| < q$, we have $|\supp P| < q$, so $P$ embeds into $[q]^k$. For each page $j$, $|\supp P \cup g_j(P)| \le |\supp P| + |P| < q$, leaving at least one color $y_j \in [q]$ disjoint from $\supp P$ and missed by page $j$ on all of $P$. No page guesses correctly on $P \times \{y\}$, and the $k$ spines have only $L(P) < |P|$ distinct views, forcing a failure on $P$ for every $n \ge 0$.
  - *Lower bound:* At $q = C_k$, every proper deficient $Q \subseteq [q]^k$ satisfies $q - |\supp Q| \le |Q|$. Assigning one distinct page $p_Q$ to each such $Q$ (so $n_0$ is the number of proper deficient subsets of $[q]^k$) lets $p_Q$ surjectively cover $[q] \setminus \supp Q$ on $Q$. Thus no deficient subset $Q$ can survive all page guesses on any valid $(x,y)$, leaving the surviving family $P(y)$ with $L(Q) \ge |Q|$ for every $Q \subseteq P(y)$. Hall's marriage theorem then matches $P(y)$ injectively into $\bigsqcup_{i=1}^k \{i\} \times \pi_i P(y)$, providing a winning spine strategy.
- **Criticality, second deletion, and disjoint palettes (Lemmas 3.2–3.3):**
  - Minimizers of $|P| + |\supp P|$ contain a critical deficient subset $Q \subseteq P$ (deleting tuples cannot increase $|\supp|$). In any critical family $P$, every nonempty axis-parallel line contains at least two points (since $|P| \ge M_k \ge 6$ and removing a singleton on an axis-parallel line drops $L(P)$ by at least $1$, preserving deficiency).
  - For two distinct small slices $S_1$ (size $t$) and $S_2$ (size $v$): if on the same axis, $u = |S_2 \setminus S_1| = v$; if on different axes $i_1 \neq i_2$, pairing each $x \in S_1 \cap S_2$ with another tuple on its $i_1$-line maps $S_1 \cap S_2$ injectively into $S_2 \setminus S_1$, proving $u \ge v - u \implies v/2 \le u \le v$ and $u > 0$. Applying $\Delta(P') \le \Delta(S') + \Delta(P' \setminus S')$ to $P' = P \setminus S_1$ holds without assuming $P'$ is critical.
  - In Lemma 3.3, uniqueness of the small slice leaves $\le k$ labels per axis in $P \setminus S$ (otherwise the $\ge k+1$ non-deleted original slices on that axis sum to $> m$). Having $|P \setminus S| > K - k^{k-2} \ge K - k^{k-1}$ forces every axis to have size $k$ and forces pairwise disjoint axis alphabets (any shared color removes an entire $k^{k-2}$-element subbox from the $k$-fold product), yielding $|\supp P| \ge |\supp(P \setminus S)| \ge k^2$.
- **Figure 1 ($k=3$):** Independently checked: 33 proper triples ($[9]^3$ subset with $3\times 3\times 3$ cube on $\{1,2,3\}\times\{4,5,6\}\times\{7,8,9\}$ and 6-point layer on $\{9\}\times\{4,5,6\}\times\{7,8\}$), $|\supp P| = 9$, projection counts $(9, 11, 12)$, $L(P) = 32$, $\Delta(P) = 1$, cost $42$.

### Question 3: Uniform Interpolation ($k \ge 7$) and Small Dimensions ($k = 3..6$)

- **Section 4 ($k \ge 7$):** Exact rational verification (`fractions.Fraction`) across $k=7..100$ confirms every bound in (4.1) and Lemma 4.1: $\frac{4}{11}V < A \le a \le \frac{3}{7}V$, $0 \le a - A \le \frac{5}{12}\delta$, $a + \delta \le B_2$, $3A > 14\delta$, $a + 2\delta \le V$, and $m/(k+1) \le V - \delta$. For Lemma 4.2, exhaustive checks over all $t \in [0, V]$ for $k=7$ ($V=117{,}649$) and $k=8$ ($V=2{,}097{,}152$) confirm exact chord slopes $\frac{k+j}{k-1}$ on $[B_j, B_{j+1}]$, convexity of $G$, $k H_d(t) \le G(t) \le t$, $G(a+\delta) \le \frac{17}{9}\delta$, and $G(V-\delta) = V - 2\delta$. Both single-slice ($\le V - \delta/9$) and two-slice (both $u \le A$ and $u \ge A$) inequalities in Proposition 4.3 hold with comfortable positive margins.
- **Section 5 ($k = 3..6$) & Lean certificates:** All partition counts (`3,4,2,4` with min `3` for $k=3$; `4,10,5,8,17` with min `4` and `51,102,121,124` with min `3` for $k=4$) and $(T, D, B, U, J, Q(U), Q(J), 2Q(U)+Q(J), V/k)$ table entries for $k=5,6$ match independent recomputation identically. In Lean (`Book/Three.lean`, `Book/FourLines.lean`, `Book/Four.lean`, `Book/Peaks.lean`, `Book/Middle.lean`), kernel proofs replace full enumeration with 29 affine certificates ($k=4$) and interval `Peak` recurrences ($k=5,6$). This accounts for the looser sufficient upper bounds `329` (vs exact `321` for $k=5$) and `3456` (vs exact `3450` for $k=6$), which still satisfy $329 - 289 = 40 < 125$ and $3456 - 3414 = 42 < 1296$ and permit starting the interval splits at $330$ and $3457$ (`3099` and `46637` remainder peaks).

### Question 4: Strict Transfer, Ordinary/Proper Rigidity, and No-Box Corollary (Section 6)

- **Strict transfer (Lemma 6.1):** Step-by-step verification confirms that closed-size gaps in dimension $d$ are nondecreasing, so $u = x - B \le B' - B \le C - D$ holds up to and including the full-face endpoint $x = B'$. Every step $s = \min(u, C - y)$ preserves or reduces $F_d(x) + F_d(y)$ via subadditivity or \eqref{eq:exchange} in dimension $d-1 \ge 1$. At the final move ($y' = p$), $x' = M_d$ and $B \le M_d$, leaving no closed size in $(M_d, x)$. In the base case $d=2$, $M_2 = 6$ and $9$ give $1 \le g \le 3$; for $k=3$, $g=3$ contradicts $x \le y$, and for $k \ge 4$, $g \le 3 < k$ holds automatically. In the inductive step $d \ge 3$, $M_d + g \le d^d + d^{d-1}$ gives $M_{d-1} + g \le d^{d-1} < k^{d-1}$ and both \eqref{eq:lr} (including equality) and \eqref{eq:peel} apply. Exhaustively checked for $d=2..5$, $k=d+1..d+4$.
- **Rigidity & No-Box (Lemmas 6.2–6.3, Theorem 1.2, Corollary 1.3):** Strict transfer forces the unique small slice at $m = M_k$ to have size $M_{k-1}$. Remainder size $k^k$ and equality in \eqref{eq:one} force a full $k$-cube, projection of the layer into the cube face, and exclusion of the slice label from the layer's support; conversely, every family of the form \eqref{eq:shape} is proper (disjoint $A_i$ make $S$ proper; $b \notin \supp S$ makes $\{b\} \times S$ proper; $b \notin A_1$ keeps it disjoint from the cube) and attains cost $M_k + k^2$ with $\Delta(P) = \Delta(S) \ge 1$. Any Cartesian box $B_1 \times \cdots \times B_k$ equal to $P$ must have $B_i = \pi_{\text{coord } i}(P)$, giving $|P| = (k+1)k^{k-1} > M_k$, impossible (`Book.book_no_box`).

### Question 5: Section 7 Two-Spine Bounds and $\mathbb{F}_8$ Strategy

- **Lemma 7.1 & Theorem 1.4:** Replacing any page guess in $\{x,y\}$ by an element of $M_{x,y} = [q] \setminus \{x,y\}$ ($|M_{x,y}| = m = q - 2 \ge v$) is valid. Fixing $(a,b)$ shows each spine can rescue at most $m$ surviving ordered pairs $(x,y)$ (bounded by $2m q(q-1)$ overall). Fixing $(x,y)$, monochromatic page-class spanning forests give $r = n - |C|$ edges staying within $U$ or $V$ with probability $\rho = \frac{u(u-1)+v(v-1)}{n(n-1)}$, yielding $\mathbb{E}(r_1 + r_2) \ge \rho r$ and $\mathbb{E}F \ge D + ((m-v)\rho - 1)r \ge D > 2m$. All four substitutions $(6,9),(3,3) \mapsto 15 > 14$, $(7,10),(3,4) \mapsto 19 > 16$, $(8,11),(4,4) \mapsto 24 > 18$, and $(9,11),(4,5) \mapsto 20 > 18$ are verified, and restricting strategies from larger palettes to smaller ones yields $\mathrm{HGP}(B_{2,6}) \le 8$, $\mathrm{HGP}(B_{2,7}) \le 9$, $\mathrm{HGP}(B_{2,8}) \le 10$, $\mathrm{HGP}(B_{2,9}) \le 10$.
- **Eight-color strategy on six pages:** For each fixed page vector $y \in \mathbb{F}_8^6$, the bipartite graph between row-slots $(1, y)$ and column-slots $(2, x)$ ($16$ vertices) has no component with more edges than vertices across all $8^6 = 262{,}144$ vectors (max edges $9$, $0$ unmatched pairs), giving a valid simultaneous deterministic spine strategy for every $y$. Independently confirmed by full simulation over all $2{,}612{,}736$ proper 8-colorings of $B_{2,6}$ ($0$ failures). (An independent probe also tested Zhai's affine formula over $\mathbb{F}_9$ for $n=7$, finding 8,568 failing page vectors, so $\mathrm{HGP}(B_{2,7}) \stackrel{?}{=} 9$ remains open.)

### Question 6: Literature & Attribution Audit

| Reference | Verification & Attribution Assessment |
| --- | --- |
| **Zhai (`arXiv:2607.25274v3`, Aug 18, 2026)** | Confirmed: Theorem 3.8 & \S9.2 (reduction to $C_k$, $C_2=11$, open questions on $C_k$ and boxes), Theorem 5.6 (two-block upper bound), Theorem 6.2 ($\mathbb{F}_8$ construction giving $\mathrm{HGP}(B_{2,6}) \ge 8$), Conjecture 9.1 ($\mathrm{HGP}(B_{2,n}) = \min\{n+3,11\}$ for $n \ge 4$). Attribution is cleanly separated: Zhai supplies the reduction and the 8-color lower bound at $n=6$; the present paper provides the $n=6..9$ counterexamples and the full $k \ge 3$ theorem and rigidity classification. |
| **Adriaensen et al. (`arXiv:2603.04909v3`, Jul 23, 2026)** | Confirmed authors (including `M. Kreiger`), title (*Hat guessing with proper colorings*), and introduction of $\mathrm{HGP}$ / book graph questions (\S5). |
| **He, Ido, Przybocki (EJC 29(1), P1.12, 2022, DOI `10.37236/10098`, `arXiv:2010.13249`)** | Confirmed ordinary eventual value $M_k$ (\S2) and Lemma 11 referencing the recursive construction. |
| **Lev, Rudnev (DCG 60(2), 493–511, 2018, DOI `10.1007/s00454-018-9975-2`, `arXiv:1610.02504`)** | Journal bibliographic metadata verified. Minor numbering note: `arXiv:1610.02504` labels the results `Theorem 1, Theorem 2, Lemma 1, Lemma 1'`, whereas `BookHats.tex` cites `Theorem 2.1, Theorem 2.2, Lemma 2.3, Theorem 2.4` from Section 2 of the published DCG version (could not inspect paywalled Springer PDF directly). |
| **Gadouleau (SIDMA 32(3), 1922–1945, 2018, DOI `10.1137/15M1044758`)** | Confirmed credit for the recursive construction $\mathcal{W}_d$. |
| **Hall (JLMS, 1935, DOI `10.1112/jlms/s1-10.37.26`)** | Citation accurate; standard JLMS series notation is volume `s1-10`, no. 1, 26–30. |
| **Subsequent work** | Broad searches found no later work resolving $C_k$ ($k \ge 3$) or the $B_{2,6..9}$ counterexamples. |

---

## 4. Exact Reproduction Commands & Results

### Toolchain & Dependency Versions Recorded in Live Run
- **Pinned Lean (`BookHats/lean/` via `lean-toolchain` `leanprover/lean4:v4.24.0`):**
  `Lean (version 4.24.0, arm64-apple-darwin23.6.0, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b, Release)`
- **Pinned Lake:** `Lake version 5.0.0-src+797c613 (Lean version 4.24.0)`
- **Resolved Mathlib commit (`git -C .lake/packages/mathlib rev-parse HEAD`):** `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`
- **Standalone Lean (`verify.sh views`):** `Lean (version 4.37.1, arm64-apple-darwin24.6.0, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`
- **Python / C++ / pdfLaTeX:** `Python 3.12.13`, `Apple clang version 21.0.0 (clang-2100.5.3.3)`, `pdfTeX 3.141592653-2.6-1.40.29 (TeX Live 2026)`

### Commands Run & Observed Outcomes

1. **`sh verify.sh integrity`** — Exit `0`  
   `PASS  SHA256SUMS (71 files)` and `PASS  lean/ORIGINAL.sha256 (47 files)`.
2. **`sh paper/build.sh`** — Exit `0`  
   Three `pdflatex` passes, zero warnings/overfull/undefined references. Baseline package PDF: 12 pages (`612 x 792 pts`), `408,790` bytes, `pdftotext` identical to rebuilt PDF (differing only in metadata timestamps and `/ID`). *(Note: following the subsequent English/TeX copyedit, `BookHats.pdf` is 12 pages, `411,969` bytes, SHA-256 `2da1a1d66d8493a3ace8976d1a5defc22ce6f0342a21acb550763393a0270101`, with `SHA256SUMS` updated and passing.)*
3. **`sh verify.sh full`** — Exit `0` (duration `3m1s`):
   - **Offline checks (`sh checks/check.sh`):** All 4 checks `PASS` (Python projections/partitions/strict transfer/constructions, C++ slicing/majority through $k=6$, two-spine counts & 262,144-vector matchings, and 262,144-vector component counts).
   - **Lean build (`lake build Book`):** `Build completed successfully (1262 jobs)` across all 38 `Book.*` modules.
   - **`Audit.lean` (`lake env lean Audit.lean`):** Exit `0`. Printed 14 definitions, 20 declaration checks, and 20 axiom lists: `Book.palette_iff` uses `[propext]`; all other 19 theorems (`Book.proper_book`, `Book.book_formula`, `Book.book_value`, `Book.construction`, `Book.upper`, `Book.obstruction_lower`, `Book.book_sizes`, `Book.book_shape`, `Book.book_nested`, `Book.book_no_box`, `Book.Iso.nested`, `Book.Iso.projection`, `Book.Iso.minimum`, `Book.Iso.ordinary`, `Book.Iso.frame`, `Book.Iso.uniform`, `Book.Iso.strict`, `Book.Iso.four_table`, `Book.Iso.budget5`, `Book.Iso.budget6`) use strictly `[propext, Classical.choice, Quot.sound]`.
   - **`Replay.lean` (`lake env lean -s 65536 --run Replay.lean`):** Exit `0`. Exact counts:
     `External imports 14. Project modules 38. Safe total constants 1634. Unsafe or partial implementation details excluded 8.`
     All 9 named theorem checks passed (`Book.proper_book`, `Book.book_formula`, `Book.book_shape`, `Book.book_sizes`, `Book.book_nested`, `Book.book_no_box`, `Book.Iso.ordinary`, `Book.Iso.frame`, `Book.Iso.strict`) and `PASS  kernel replay`.
   - **`CompareGame.lean` (`lake env lean CompareGame.lean`):** Exit `0`. `VisibleGame.equivalence` and `VisibleGame.transfer` depend on `[propext, Quot.sound]`; **`VisibleGame.main_result`** compiled cleanly against `Book.proper_book` and depends strictly on `[propext, Classical.choice, Quot.sound]`.
4. **`sh verify.sh views`** (default `v4.37.1` and explicit `LEAN=.../v4.37.1/bin/lean`) — Exit `0`  
   Verified `VisibleGame.equivalence` and `VisibleGame.transfer` (`[propext, Quot.sound]`).

### Discrepancies with `BookHats/logs/README.md`
1. **Manifest warning (`recorded/build.txt`, `recorded/audit.txt`, `recorded/replay.txt`):** The archived Dec 22 logs have a 1-line leading warning (`warning: manifest out of date: source kind (git/path) of dependency 'mathlib' changed`) because they ran against a path manifest; running `lake update` in `verify.sh full` eliminates this warning. Apart from that 1-line header, `diff -u` against `Audit.lean` and `Replay.lean` is byte-for-byte identical.
2. **Resolution of "Still to rerun" in `logs/README.md`:** `logs/README.md` explicitly noted that the pinned Lean 4.24.0 toolchain had not yet been downloaded on the preparation machine and that the full build, audit, replay, and integration of `VisibleGame.main_result` in `CompareGame.lean` remained to be run. Our live run closes this gap completely under Lean 4.24.0 / Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
3. **Host Python minor version:** `logs/offline.txt` recorded `Python 3.12.14`; the reproduction host ran `Python 3.12.13` (both satisfy $\ge 3.10$).

---

## 5. Independent Computational Audit Summary

Freshly authored Python (`fractions.Fraction`) and C++17 checks (independent of `BookHats/checks/`) confirmed:
- Exact values of $M_k, C_k$ ($k=3..7$), Proposition 3.1 / Figure 1 constructions ($k=3..7$), and independent slice-knapsack DP equality with Lev–Rudnev's $F_d(t)$ for $d=1..6$ up to $t = 50{,}094$.
- Exhaustive polygonal majorant verification ($G(t) \ge k H_d(t)$) for $k=7$ ($0 \le t \le 117{,}649$) and $k=8$ ($0 \le t \le 2{,}097{,}152$), plus exact rational checks of Lemma 4.1 / Prop. 4.3 for $k=7..100$.
- All 16 `Peak 4` bounds (`bound4_329`..`bound4_599`), 24 `Peak 5` bounds (`bound5_3456`..`bound5_7757`), 29 `FourLines.lean` affine certificates, and all 13,173 `(m, l, p, n)` tuples in `Four.lean`.
- Exhaustive strict-transfer checks ($d=2..5$) and Appendix A $k=3$ dual certificates ($34 + 50$ cases) and planar table ($p=1..8$).
- Full two-spine brute-force verification of $7^6 = 117{,}649$ six-guess words (min sum `300`, `5040` minimizers) and Lemma 7.1 partition bounds, plus a complete **game simulation over all $2{,}612{,}736$ proper 8-colorings of $B_{2,6}$** using Zhai's $\mathbb{F}_8$ page map and bipartite slot matchings (`0` failures across all `262,144` page vectors).
- **Historical vs current check scripts:** The older `Book-hats-checks.zip/slices.cpp` contained two off-by-one bugs (`N = m0 + k*k - 2*k - 1` omitting $s = 2k$, and `need = k*k - (m - m0)` instead of `k*k - max(0, m - m0 - 1)`), **both already fixed** in `BookHats/checks/independent.cpp`. One minor script trap remains in `BookHats/checks/check.sh`: unlike root `BookHats/verify.sh` (which checks `sys.version_info < (3,10)`), `checks/check.sh` does not guard the Python version and fails with `AttributeError: 'int' object has no attribute 'bit_count'` if invoked directly when `/usr/bin/python3` is Python 3.9.

---

## 6. Publication Blockers vs. Non-Blocking Findings

No mathematical or formal-verification blockers exist, and **no Lean proof files in `BookHats/lean/` need to be or were modified**. The remaining items are cleanly separated into pre-release packaging items (to complete before public upload) and optional non-blocking refinements.

### A. Pre-Release Author / Packaging Items (Complete Before Public Upload)

| # | Location | Issue & Why It Matters | Minimal Proposed Correction |
| --- | --- | --- | --- |
| 1 | `BookHats/submission/metadata.md` & `publish/hexagon/HEXAGON_SUBMISSION.md` | Author ORCID (`[ORCID_TO_FILL]`), distribution license (e.g., CC BY 4.0 for preprint; Apache-2.0 staged for Lean code), and AI-training preference are unconfirmed. Required by Hexagon/venue submission forms. | Fill in verified ORCID, select preprint/code licenses, and confirm AI-training preference before uploading. |
| 2 | `BookHats/paper/BookHats.tex` (title block `\date{...}`) | **Observed in baseline Dec 26 draft (already resolved):** Baseline draft read `December 26, 2026. Preprint for independent review.` | Already resolved in the copyedited `BookHats/paper/BookHats.tex` (line 36: `\date{December 26, 2026}`); update only if submitting on a later date. |
| 3 | `BookHats/logs/README.md` | Still contains `"Still to rerun"` noting the pinned Lean 4.24.0 / `CompareGame.lean` run was pending, which has now been completed and verified. | Update `logs/README.md` to record the verified Lean 4.24.0 / Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` run (`VisibleGame.main_result` included) and refresh `SHA256SUMS` if `logs/README.md` or `BookHats.tex` is edited. |

### B. Non-Blocking Expositional, Bibliographic, and Tooling Suggestions

| # | Location | Observation | Minimal Proposed Correction |
| --- | --- | --- | --- |
| 1 | `BookHats/checks/check.sh` | Invoking `sh checks/check.sh` directly fails on hosts where default `python3` is $< 3.10$ because `finite.py` uses `int.bit_count()`. Root `verify.sh` already guards this. | Add the same `sys.version_info >= (3, 10)` check (or `bin(x).count("1")` fallback in `finite.py`) in `checks/check.sh`. |
| 2 | `paper/BookHats.tex`, Appendix B.2 (`Book/FourLines.lean`) | **Observed in baseline Dec 26 draft (already resolved):** Baseline prose stated `lineTest` checked $\ell t \le (\ell - 1)p$, whereas `FourLines.lean` actually checks `l * t ≤ (l - 1) * hi` using the interval upper bound `hi ≥ p` (stronger and sound). | Already resolved in the copyedited `BookHats/paper/BookHats.tex` (lines 625–629, now explicitly using $\mathrm{hi}\ge p$ and $\ell t\le(\ell-1)\mathrm{hi}$). |
| 3 | `paper/BookHats.tex`, Bibliography (`[Hall]`, `[LR]`) | Standard JLMS notation for Hall (1935) is volume `s1-10`; Lev–Rudnev's `arXiv:1610.02504` uses `Theorem 1, Theorem 2, Lemma 1, Lemma 1'` rather than `2.1–2.4`. | Optionally use `s1-10` for Hall (1935) and verify DCG print Theorem `2.1–2.4` numbers if consulting the publisher PDF. |
| 4 | `paper/BookHats.tex`, Prop. 2.1, Eq. \eqref{eq:range}, Lemma 3.2, Lemma 4.2, Lemma 6.1, §7 | Small expositional transitions (e.g., $|\supp P| < q$ before embedding; $k < s - k + 1 \implies s \ge 2k$; $P \setminus \{x\} \neq \emptyset$ from $|P| \ge 6$; $g \le 3 < k$ for $k \ge 4$ in $d=2$; naming the 16 bipartite vertices $(1,y)$ and $(2,x)$ in §7). | Minor 1-sentence clarifications (several of which were already incorporated during the post-audit TeX copyedit). |
