module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-! Finite information inequalities and the last normalization step. -/
namespace IngletonMission
open scoped BigOperators
noncomputable section

variable {n : ℕ} {α β γ : Type}

/-- Entropy of Y on a finite sample space, computed by averaging
the surprisal of its fibre over input atoms. Null atoms contribute zero. -/
def entropy [DecidableEq α] (p : Fin n → ℝ) (Y : Fin n → α) : ℝ :=
  -(∑ i : Fin n, p i * Real.log (∑ j : Fin n, if Y j = Y i then p j else 0))

def pair (X : Fin n → α) (Y : Fin n → β) (i : Fin n) : α × β := (X i, Y i)

def mutualInfo [DecidableEq α] [DecidableEq β]
    (p : Fin n → ℝ) (X : Fin n → α) (Y : Fin n → β) : ℝ :=
  entropy p X + entropy p Y - entropy p (pair X Y)

def conditional [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (p : Fin n → ℝ) (X : Fin n → α) (Y : Fin n → β) (Z : Fin n → γ) : ℝ :=
  entropy p (pair X Z) + entropy p (pair Y Z) - entropy p Z -
    entropy p (pair (pair X Y) Z)

def violation (p : Fin n → ℝ) (A B C D : Fin n → ℕ) : ℝ :=
  mutualInfo p A B - conditional p A B C - conditional p A B D - mutualInfo p C D

def inputBudget (p : Fin n → ℝ) (A B C D : Fin n → ℕ) : ℝ :=
  conditional p C (pair A B) D + conditional p D (pair A B) C

variable {ι : Type} [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def mass (p : ι → ℝ) (X : ι → α) (a : α) : ℝ :=
  ∑ i, if X i = a then p i else 0

theorem atom_le (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (X : ι → α) (i : ι) :
    p i ≤ mass p X (X i) := by
  have h := Finset.single_le_sum (f := fun j => if X j = X i then p j else 0)
    (fun j _ => by split <;> simp [hp]) (Finset.mem_univ i)
  simpa [mass] using h

theorem refine (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (X : Fin n → α) (Y : Fin n → β) (hf : ∀ i j, Y j = Y i → X j = X i) :
    entropy p X ≤ entropy p Y := by
  apply neg_le_neg
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : p i = 0
  · simp [hi]
  apply mul_le_mul_of_nonneg_left _ (hp i)
  apply Real.log_le_log (lt_of_lt_of_le (lt_of_le_of_ne (hp i) (Ne.symm hi)) (atom_le p hp Y i))
  apply Finset.sum_le_sum
  intro j _
  by_cases h : Y j = Y i
  · simp [h,hf i j h]
  · simp [h]; split <;> simp [hp]

theorem compare_mass (p : Fin n → ℝ) (X : Fin n → α)
    (q : ι → ℝ) (hq : ∀ j, 0 ≤ q j) (Y : ι → α) :
    (∑ i, p i * (mass q Y (X i) / mass p X (X i))) ≤ ∑ j, q j := by
  simp only [mass, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  let m := mass p X (Y j)
  calc
    _ = (∑ i, if X i = Y j then p i else 0) * (q j * m⁻¹) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases he : X i = Y j
      · simp [he, m, mass]
      · simp [he, Ne.symm he]
    _ ≤ q j := by
      change m * (q j * m⁻¹) ≤ q j
      by_cases hm : m = 0
      · simpa [hm] using hq j
      · rw [mul_left_comm, mul_inv_cancel₀ hm, mul_one]

/-- Gibbs' inequality for pushforwards with distinct finite sample spaces. -/
theorem compare_log (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (X : Fin n → α)
    (q : ι → ℝ) (hq : ∀ j, 0 ≤ q j) (Y : ι → α)
    (ht : ∑ j, q j ≤ ∑ i, p i) (hs : ∀ i, 0 < p i → 0 < mass q Y (X i)) :
    (∑ i, p i * Real.log (mass q Y (X i))) ≤ ∑ i, p i * Real.log (mass p X (X i)) := by
  rw [← sub_nonpos, ← Finset.sum_sub_distrib]
  refine le_trans (b := ∑ i, (p i * (mass q Y (X i) / mass p X (X i)) - p i)) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    rcases (hp i).eq_or_lt with hi | hi
    · simp [← hi]
    have hx := lt_of_lt_of_le hi (atom_le p hp X i)
    have hy := hs i hi
    have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h
    simpa only [mul_sub, mul_one] using mul_le_mul_of_nonneg_left h (hp i)
  · rw [Finset.sum_sub_distrib, sub_nonpos]
    exact (compare_mass p X q hq Y).trans ht

theorem subadd (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (X : Fin n → α) (Y : Fin n → β) :
    entropy p (pair X Y) ≤ entropy p X + entropy p Y := by
  let q := fun t : Fin n × Fin n => p t.1 * p t.2
  let Z := fun t : Fin n × Fin n => (X t.1,Y t.2)
  have hq : ∀ j, 0 ≤ q j := fun j => mul_nonneg (hp _) (hp _)
  have ht : ∑ j, q j ≤ ∑ i, p i := by
    simp only [q, Fintype.sum_prod_type, ← Finset.mul_sum, h1, mul_one, le_refl]
  have hm (i : Fin n) : mass q Z (pair X Y i) = mass p X (X i) * mass p Y (Y i) := by
    unfold mass
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hx : X j = X i <;> by_cases hy : Y k = Y i <;> simp [Z,pair,q,hx,hy]
  have h := compare_log p hp (pair X Y) q hq Z ht (by
    intro i hi
    rw [hm]
    exact mul_pos (hi.trans_le (atom_le p hp X i)) (hi.trans_le (atom_le p hp Y i)))
  have g : (∑ i, p i * Real.log (mass q Z (pair X Y i))) =
      (∑ i, p i * Real.log (mass p X (X i))) + ∑ i, p i * Real.log (mass p Y (Y i)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases (hp i).eq_or_lt with hi | hi
    · simp [← hi]
    rw [hm, Real.log_mul (hi.trans_le (atom_le p hp X i)).ne'
      (hi.trans_le (atom_le p hp Y i)).ne', mul_add]
  rw [g] at h
  unfold mass at h
  unfold entropy
  linarith

/-- The conditional product measure is supported on matching Z-fibres. -/
theorem conditional_nonneg (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (X : Fin n → α) (Y : Fin n → β) (Z : Fin n → γ) :
    0 ≤ conditional p X Y Z := by
  let q := fun t : Fin n × Fin n =>
    p t.1 * ((if Z t.2 = Z t.1 then p t.2 else 0) * (mass p Z (Z t.1))⁻¹)
  let T := fun t : Fin n × Fin n => ((X t.1, Y t.2),Z t.1)
  let J := pair (pair X Y) Z
  have hq : ∀ j, 0 ≤ q j := by
    intro j
    apply mul_nonneg (hp _)
    apply mul_nonneg
    · split <;> simp [hp]
    · exact inv_nonneg.mpr ((hp _).trans (atom_le p hp Z j.1))
  have ht : ∑ j, q j ≤ ∑ i, p i := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro j _
    simp only [q, ← Finset.mul_sum, ← Finset.sum_mul]
    change p j * (mass p Z (Z j) * (mass p Z (Z j))⁻¹) ≤ p j
    by_cases h : mass p Z (Z j) = 0
    · simpa [h] using hp j
    · rw [mul_inv_cancel₀ h, mul_one]
  have hm (i : Fin n) : mass q T (J i) =
      mass p (pair X Z) (pair X Z i) * mass p (pair Y Z) (pair Y Z i) / mass p Z (Z i) := by
    rw [div_eq_mul_inv]
    unfold mass
    rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hz : Z j = Z i
    · by_cases hx : X j = X i <;> by_cases hy : Y k = Y i <;>
        by_cases hk : Z k = Z i <;> simp [q, J, T, pair, hz, hx, hy, hk, mass, mul_assoc]
    · simp [T,J,pair,hz]
  have h := compare_log p hp J q hq T ht (by
    intro i hi
    rw [hm]
    exact div_pos (mul_pos (hi.trans_le (atom_le p hp (pair X Z) i))
      (hi.trans_le (atom_le p hp (pair Y Z) i))) (hi.trans_le (atom_le p hp Z i)))
  have g : (∑ i, p i * Real.log (mass q T (J i))) =
      (∑ i, p i * Real.log (mass p (pair X Z) (pair X Z i))) +
      (∑ i, p i * Real.log (mass p (pair Y Z) (pair Y Z i))) -
      (∑ i, p i * Real.log (mass p Z (Z i))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases (hp i).eq_or_lt with hi | hi
    · simp [← hi]
    have hx := (hi.trans_le (atom_le p hp (pair X Z) i)).ne'
    have hy := (hi.trans_le (atom_le p hp (pair Y Z) i)).ne'
    have hz := (hi.trans_le (atom_le p hp Z i)).ne'
    rw [hm, Real.log_div (mul_ne_zero hx hy) hz, Real.log_mul hx hy, mul_sub, mul_add]
  rw [g] at h
  dsimp only [J] at h
  unfold mass at h
  unfold conditional entropy
  linarith

theorem swap_entropy (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (X : Fin n → α) (Y : Fin n → β) :
    entropy p (pair X Y) = entropy p (pair Y X) := by
  apply le_antisymm <;> apply refine p hp <;> simp [pair, and_comm]

/-- The denominator in the paper is at most the joint entropy. -/
theorem budget_bound (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (A B C D : Fin n → ℕ) :
    inputBudget p A B C D ≤ entropy p (pair (pair A B) (pair C D)) := by
  have h := subadd p hp h1 C D
  have k := swap_entropy p hp C D
  have h₂ := refine p hp (pair (pair A B) D) (pair (pair C (pair A B)) D)
    (by simp [pair]; grind)
  have h₃ := refine p hp (pair (pair A B) C) (pair (pair D (pair A B)) C)
    (by simp [pair]; grind)
  have h₄ := refine p hp (pair C D) (pair (pair A B) (pair C D)) (by simp [pair])
  unfold inputBudget conditional
  linarith

theorem budget_nonneg (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (A B C D : Fin n → ℕ) :
    0 ≤ inputBudget p A B C D :=
  add_nonneg (conditional_nonneg p hp C (pair A B) D) (conditional_nonneg p hp D (pair A B) C)

/-- Two nonnegative information terms measure the excess above the violation
in the difference between the candidate bin thresholds. -/
theorem rate_identity (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A B C D : Fin n → ℕ) :
    entropy p (pair (pair A B) C) - entropy p (pair B C) -
      (entropy p (pair (pair C D) A) - entropy p (pair C D)) =
    violation p A B C D + conditional p A D B + conditional p C D A := by
  have h : entropy p (pair (pair A D) B) = entropy p (pair (pair A B) D) := by
    apply le_antisymm <;> apply refine p hp <;> simp [pair] <;> grind
  unfold violation mutualInfo conditional
  rw [h, swap_entropy p hp D B, swap_entropy p hp C A, swap_entropy p hp D A]
  ring

theorem rate_strict (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A B C D : Fin n → ℕ) (h : 0 < violation p A B C D) :
    entropy p (pair (pair C D) A) - entropy p (pair C D) <
      entropy p (pair (pair A B) C) - entropy p (pair B C) := by
  have hu := conditional_nonneg p hp A D B
  have hv := conditional_nonneg p hp C D A
  linarith [rate_identity p hp A B C D]

def joint (p : Fin n → ℝ) (A B C D : Fin n → ℕ) : ℝ :=
  entropy p (pair (pair A B) (pair C D))

/-- The proposed normalized bound follows from the stronger input-budget inequality. -/
theorem normalize_bound (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (A B C D : Fin n → ℕ) (hq : 0 < joint p A B C D)
    (hv : 209086518172743861009326103218 * violation p A B C D ≤
      30692449667663623017577378043 * inputBudget p A B C D) :
    violation p A B C D / joint p A B C D ≤
      (30692449667663623017577378043 : ℝ) / 209086518172743861009326103218 := by
  rw [div_le_div_iff₀ hq (by norm_num : (0:ℝ) < 209086518172743861009326103218)]
  unfold joint
  linarith [budget_bound p hp h1 A B C D]

end
end IngletonMission
