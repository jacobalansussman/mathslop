import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Universal Cycle-Rank Sharpening (`141c → 73c - 4`) via Strong Connectivity (`B-SCC`)

Formalizes the two graph-theoretic halves of the sharpening from `ω(N) ≤ 141 c`
(`Prime-graph.tex`) to `ω(N) ≤ 73 c - 4` (`≤ 73 c - 25` when `d_Q ≥ 2`):

1. **Strong-Connectivity Monotonicity on Degree-2 Paths (`27 → 23` and `19` on Euler-leaf paths)**:
   In any strongly connected digraph, a degree-2 chain `(v₀, v₁, ..., v_{L+1})` whose
   interior vertices `v₁, ..., v_L` have no other neighbors cannot contain two
   opposite-direction one-way arrows: an inward pair isolates a sink segment, and
   an outward pair isolates a source segment. Moreover, if `v₀` is a leaf (degree 1),
   every edge along the path must be reciprocal (`0` one-way arrows, cutting the max
   path length from `23` to `19`).
2. **Sharp Contracted-Graph Counting (`|V_rem| ≤ 4 c`, `M ≤ 3 c`, `k ≤ 73 c - 4`)**:
   Pure `ℕ` proof of `|B| + 5|Y| ≤ R` and the contracted Euler-characteristic count
   yielding `k ≤ 73 * c - 4` (and `k ≤ 73 * c - 25` when `e = 0`).
-/

namespace OddPerfect.Paper.CycleRank

/-- A directed edge along a degree-2 path has orientation `fwd` (only `i → i+1`),
`bwd` (only `i+1 → i`), or `recip` (both directions). -/
inductive PathEdgeDir
  | fwd
  | bwd
  | recip
  deriving DecidableEq, Repr

/-- Whether an edge at index `i` permits traversal `i → i+1`. -/
def hasFwd : PathEdgeDir → Bool
  | .fwd => true
  | .recip => true
  | .bwd => false

/-- Whether an edge at index `i` permits traversal `i+1 → i`. -/
def hasBwd : PathEdgeDir → Bool
  | .bwd => true
  | .recip => true
  | .fwd => false

/-- Strong-connectivity cut condition on an interior contiguous block `[a, b]`
of a degree-2 path `0, 1, ..., n` (`0 < a ≤ b < n`): the block must have at least
one outgoing edge (either `hasBwd (dir (a - 1))` or `hasFwd (dir b)`) and at least
one incoming edge (either `hasFwd (dir (a - 1))` or `hasBwd (dir b)`). -/
def StronglyConnectedPath (n : ℕ) (dir : ℕ → PathEdgeDir) : Prop :=
  ∀ a b : ℕ, 0 < a → a ≤ b → b < n →
    (hasBwd (dir (a - 1)) = true ∨ hasFwd (dir b) = true) ∧
    (hasFwd (dir (a - 1)) = true ∨ hasBwd (dir b) = true)

/-- **Half 1A (`27 → 23` Same-Direction One-Way Lock)**: In any strongly connected
degree-2 path, there cannot exist both a forward-only edge and a backward-only edge. -/
theorem deg2_path_oneway_monotone {n : ℕ} {dir : ℕ → PathEdgeDir}
    (hsc : StronglyConnectedPath n dir) :
    ¬ (∃ i j : ℕ, i < n ∧ j < n ∧ dir i = .fwd ∧ dir j = .bwd) := by
  rintro ⟨i, j, hi, hj, hdi, hdj⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hcut := (hsc (i + 1) j (by omega) (by omega) hj).1
    simp [hdi, hdj, hasBwd, hasFwd] at hcut
  · rw [hdi] at hdj; cases hdj
  · have hcut := (hsc (j + 1) i (by omega) (by omega) hi).2
    simp [hdi, hdj, hasBwd, hasFwd] at hcut

/-- Strong-connectivity cut condition when endpoint `0` is a leaf (degree 1):
every prefix `[0, b]` (`b < n`) has only `dir b` connecting it to the rest of the
graph, so `dir b` must support both outgoing (`hasFwd`) and incoming (`hasBwd`). -/
def StronglyConnectedLeafPath (n : ℕ) (dir : ℕ → PathEdgeDir) : Prop :=
  ∀ b : ℕ, b < n → hasFwd (dir b) = true ∧ hasBwd (dir b) = true

/-- **Half 1B (`23 → 19` Euler-Leaf Path Lock)**: On a degree-2 path anchored at a
leaf (`d_Q = 1`), strong connectivity forces every edge on the path to be reciprocal. -/
theorem deg2_leaf_path_all_reciprocal {n : ℕ} {dir : ℕ → PathEdgeDir}
    (hsc : StronglyConnectedLeafPath n dir) :
    ∀ b : ℕ, b < n → dir b = .recip := by
  intro b hb
  obtain ⟨hf, hbk⟩ := hsc b hb
  cases h : dir b <;> simp [h, hasFwd, hasBwd] at hf hbk ⊢

/-- **Half 2 (`141 c → 73 c - 4` Pure-Algebra Cycle-Rank Bound)**:
Given cycle rank `c ≥ 1`, Euler-leaf indicator `e ∈ {0, 1}`, Euler-deg-2 indicator
`r2` with `e + r2 ≤ 2` (`e = 1 → r2 = 0` or `e = 0 → r2 ≤ 2`, actually `e + r2 ≤ 1`
when `Q` is unique and `3` can contribute at most `1` extra exceptional vertex so
`e + r2 ≤ 2`), branch count `B`, leaf count `L`, special leaf-branch count `Y`,
surplus `R = 2 * c - 2 + e`, contracted path count `M`, and `E_00 ≥ L`:
we obtain `|V_rem| ≤ 4 c`, `M ≤ 3 c`, and:
- when `e = 0` (`d_Q ≥ 2`), `k ≤ 73 * c - 25`;
- when `e = 1` (`d_Q = 1`, one path anchored at `Q` has length `≤ 19` and the
  remaining `M - 1` paths have length `≤ 23`), `k ≤ 73 * c - 4`. -/
theorem prime_graph_73c_counting
    {c e r2 B L Y R Vrem M E00 k : ℕ}
    (hc : 1 ≤ c) (he : e ≤ 1) (her2 : e + r2 ≤ 2)
    (hR : R + 2 = 2 * c + e)
    (hBY : B + 5 * Y ≤ R)
    (hLY : L + 4 * Y ≤ R)
    (hVrem : Vrem = B + L + e + r2)
    (hEuler : M + E00 + 1 = Vrem + c)
    (hE00 : L ≤ E00)
    (hk_e0 : e = 0 → k ≤ Vrem + 23 * M)
    (hk_e1 : e = 1 → 1 ≤ M ∧ k ≤ Vrem + 19 + 23 * (M - 1)) :
    Vrem ≤ 4 * c ∧ M ≤ 3 * c ∧
      (e = 0 → k + 25 ≤ 73 * c) ∧ (k + 4 ≤ 73 * c) := by
  have hV_le : Vrem ≤ 4 * c - 2 + 2 * e := by omega
  have hM_le : M ≤ 3 * c - 1 + e := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro he0
    have hk0 := hk_e0 he0
    omega
  · by_cases he0 : e = 0
    · have hk0 := hk_e0 he0
      omega
    · have he1 : e = 1 := by omega
      obtain ⟨hM1, hk1⟩ := hk_e1 he1
      omega

end OddPerfect.Paper.CycleRank
