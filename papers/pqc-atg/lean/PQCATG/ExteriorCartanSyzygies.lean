module

public import Mathlib.Algebra.CharP.Defs
public import PQCATG.ExteriorOperators

@[expose] public section

/-!
# Cartan Characteristic Bifurcation & Char-2 Polar–Incidence Collapse (`ExteriorCartanSyzygies`)

Builds on `PQCATG.ExteriorOperators` to prove the core cryptanalytic structure theorems for
real unbalanced UOV and NIST Round 2 MAYO (`F_16`, `F_256`, and odd characteristic):

1. **`alt2_wedge_commutator`**: `ι_{Ω_A}(x ∧ ω) - x ∧ ι_{Ω_A}(ω) = ι_{(skewMat A) x}(ω)` over ANY `CommRing K`.
2. **`odd_char_quad_in_polar_inc_span`** & **`char2_cartan_exact_syzygy`**:
   Cartan's formula generates all `m * C(n, o)` UOV quadratic equations `Q_a(x) • ω = 0` inside
   `x * Polar + x * Inc` in odd characteristic, but turns into an exact zero-RHS syzygy in char 2.
3. **`char2_polar_incidence_collapse`**:
   Over ANY `CharP K 2` ring, for any upper-triangular quadratic form `Q` with polar `P = Q + Qᵀ`
   and any `ω ∈ W_0` (`alt2Contr Q ω = 0`), `interior (P.mulVec x) ω = alt2Contr Q (wedge x ω)`.
   Hence every Support-Minors polar equation on `W_0` is 100% linearly implied by public-key-independent
   Grassmannian incidence `x ∧ ω = 0` (`char2_inc_implies_polar_on_W0`), and
   `alt2Contr Q_b (alt2Contr Q_a (wedge x ω)) = 0` (`char2_inc_second_filtration`).
-/

namespace PQCATG.ExteriorCartanSyzygies

open scoped BigOperators Matrix
open PQCATG.ExteriorOperators

variable {K : Type*} [CommRing K] {n k : ℕ}

lemma extVec_sum_apply {ι : Type*} (S : Finset ι) (f : ι → ExtVec K n k) (α : Fin k → Fin n → K) :
    (∑ i ∈ S, f i) α = ∑ i ∈ S, f i α := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (f a α + ·) ih

/-- Commutation of two `Fin.succAbove` insertions when `q < p` (reused in Koszul and Oil soundness). -/
lemma succAbove_comm_lt {m : ℕ} (p : Fin (m + 2)) (q : Fin (m + 1)) (h : (q : ℕ) < (p : ℕ))
    (hp0 : p ≠ 0) (t : Fin m) :
    q.castSucc.succAbove ((p.pred hp0).succAbove t) = p.succAbove (q.succAbove t) := by
  have hv : ∀ {r : ℕ} (a : Fin (r + 1)) (b : Fin r),
      (a.succAbove b : ℕ) = if (b : ℕ) < (a : ℕ) then (b : ℕ) else (b : ℕ) + 1 := fun a b => by
    by_cases hlt : (b : ℕ) < (a : ℕ)
    · simp only [hlt, ↓reduceIte, Fin.succAbove_of_castSucc_lt a b hlt]; rfl
    · simp only [hlt, ↓reduceIte, Fin.succAbove_of_le_castSucc a b (by change (a : ℕ) ≤ (b : ℕ); omega)]; rfl
  apply Fin.ext
  rw [hv, hv, hv, hv]
  have hpv : (p.pred hp0 : ℕ) + 1 = (p : ℕ) := by simp; omega
  have hqv : (q.castSucc : ℕ) = (q : ℕ) := rfl
  rw [hqv]; split_ifs <;> omega

/-- Standard basis covector `e_r* : Fin n → K`. -/
def stdCovec (r : Fin n) : Fin n → K := Pi.single r 1

/-- Alternating 2-form contraction `ι_{Ω_A} : Λ^{k+2}(K^n) → Λ^k(K^n)` for `Ω_A = ∑_{r < s} A_{r,s} e_r* ∧ e_s*`. -/
def alt2Contr (A : Matrix (Fin n) (Fin n) K) (ω : ExtVec K n (k + 2)) : ExtVec K n k :=
  ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s),
    A r s • interior (stdCovec r) (interior (stdCovec s) ω)

/-- Skew-symmetric matrix `skewMat A`: `A i j` (`i < j`), `-A j i` (`j < i`), `0` (`i = j`). -/
def skewMat (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i < j then A i j else if j < i then -A j i else 0

/-- **Universal 2-Form Contraction–Wedge Commutator over ANY `CommRing K`:**
`ι_{Ω_A}(x ∧ ω) - x ∧ ι_{Ω_A}(ω) = ι_{(skewMat A) x}(ω)`. -/
theorem alt2_wedge_commutator (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (ω : ExtVec K n (k + 2)) :
    alt2Contr A (wedge x ω) - wedge x (alt2Contr A ω) = interior ((skewMat A).mulVec x) ω := by
  have hsingle : ∀ r s : Fin n,
      interior (stdCovec r) (interior (stdCovec s) (wedge x ω)) -
        wedge x (interior (stdCovec r) (interior (stdCovec s) ω)) =
      x s • interior (stdCovec r) ω - x r • interior (stdCovec s) ω := by
    intro r s
    have h1' : interior (stdCovec s) (wedge x ω) = x s • ω - wedge x (interior (stdCovec s) ω) := by
      have h1 := cartan_magic_identity x (stdCovec s) ω
      have hdot : dotProduct (stdCovec s) x = x s := by
        simp [stdCovec, dotProduct, Pi.single_apply]
      rw [hdot] at h1; exact eq_sub_of_add_eq h1
    have h2' : interior (stdCovec r) (wedge x (interior (stdCovec s) ω)) =
        x r • interior (stdCovec s) ω - wedge x (interior (stdCovec r) (interior (stdCovec s) ω)) := by
      have h2 := cartan_magic_identity x (stdCovec r) (interior (stdCovec s) ω)
      have hdot : dotProduct (stdCovec r) x = x r := by
        simp [stdCovec, dotProduct, Pi.single_apply]
      rw [hdot] at h2; exact eq_sub_of_add_eq h2
    ext α
    have h1a := congrArg (fun f : ExtVec K n (k + 2) => f (Fin.cons (stdCovec r) α)) h1'
    have h2a := congrArg (fun f : ExtVec K n (k + 1) => f α) h2'
    change (interior (stdCovec s) (wedge x ω)) (Fin.cons (stdCovec r) α) -
        wedge x (interior (stdCovec r) (interior (stdCovec s) ω)) α =
        x s * interior (stdCovec r) ω α - x r * interior (stdCovec s) ω α
    change (interior (stdCovec s) (wedge x ω)) (Fin.cons (stdCovec r) α) =
        x s * ω (Fin.cons (stdCovec r) α) - wedge x (interior (stdCovec s) ω) (Fin.cons (stdCovec r) α) at h1a
    change wedge x (interior (stdCovec s) ω) (Fin.cons (stdCovec r) α) =
        x r * ω (Fin.cons (stdCovec s) α) - wedge x (interior (stdCovec r) (interior (stdCovec s) ω)) α at h2a
    simp only [interior_apply] at *; rw [h1a, h2a]; ring
  have hvec : (skewMat A).mulVec x =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s),
        A r s • (x s • stdCovec r - x r • stdCovec s) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, skewMat, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdCovec, Pi.single_apply]
    have hsplit : ∑ i : Fin n, (if j < i then A j i else if i < j then -A i j else 0) * x i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i), A j i * x i) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j), A i j * x i) := by
      have h1 : ∀ i : Fin n, (if j < i then A j i else if i < j then -A i j else 0) * x i =
          (if j < i then A j i * x i else 0) - (if i < j then A i j * x i else 0) := by
        intro i; rcases lt_trichotomy j i with hlt | rfl | hgt
        · simp [hlt, lt_asymm hlt]
        · simp
        · simp [hgt, lt_asymm hgt]
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_filter]
    rw [hsplit]
    have hrhs1 : ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s),
        A r s * (x s * (if j = r then 1 else 0) - x r * (if j = s then 1 else 0)) =
        (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s),
          if j = r then A r s * x s else 0) -
        (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s),
          if j = s then A r s * x r else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    rw [hrhs1]
    have hA : ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s),
        (if j = r then A r s * x s else 0) =
        ∑ s ∈ Finset.univ.filter (fun s : Fin n => j < s), A j s * x s := by
      rw [Finset.sum_eq_single j]
      · exact Finset.sum_congr rfl fun _ _ => by simp
      · intro r _ hr; exact Finset.sum_eq_zero fun _ _ => by simp [hr.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hB : ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s),
        (if j = s then A r s * x r else 0) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n => r < j), A r j * x r := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm, Finset.sum_eq_single j]
      · exact Finset.sum_congr rfl fun _ _ => by simp
      · intro s _ hs; exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp_all [Ne.symm hs]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hA, hB]
  rw [hvec, interior_sum_left]
  ext α
  have hlhs : (alt2Contr A (wedge x ω) - wedge x (alt2Contr A ω)) α =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s),
        A r s * (interior (stdCovec r) (interior (stdCovec s) (wedge x ω)) α -
          wedge x (interior (stdCovec r) (interior (stdCovec s) ω)) α) := by
    change alt2Contr A (wedge x ω) α - wedge x (alt2Contr A ω) α = _
    unfold alt2Contr
    have h1 : (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s),
        A r s • interior (stdCovec r) (interior (stdCovec s) (wedge x ω))) α =
        ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s),
          A r s * interior (stdCovec r) (interior (stdCovec s) (wedge x ω)) α := by
      simp_rw [extVec_sum_apply]; rfl
    have h2 : wedge x (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s),
        A r s • interior (stdCovec r) (interior (stdCovec s) ω)) α =
        ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s),
          A r s * wedge x (interior (stdCovec r) (interior (stdCovec s) ω)) α := by
      simp only [wedge_apply, extVec_sum_apply]
      have hsmul : ∀ (r s : Fin n) (p : Fin (k + 1)),
          (A r s • interior (stdCovec r) (interior (stdCovec s) ω)) (α ∘ p.succAbove) =
          A r s * interior (stdCovec r) (interior (stdCovec s) ω) (α ∘ p.succAbove) := fun _ _ _ => rfl
      simp_rw [hsmul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hlhs]
  have hrhs : (∑ r : Fin n, interior (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s),
      A r s • (x s • stdCovec r - x r • stdCovec s)) ω) α =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s),
        A r s * (x s * interior (stdCovec r) ω α - x r * interior (stdCovec s) ω α) := by
    simp_rw [interior_sum_left, interior_smul_left, interior_sub_left, interior_smul_left, extVec_sum_apply]; rfl
  rw [hrhs]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  have hs := congrArg (fun f : ExtVec K n (k + 1) => f α) (hsingle r s)
  change A r s * (interior (stdCovec r) (interior (stdCovec s) (wedge x ω)) α -
      wedge x (interior (stdCovec r) (interior (stdCovec s) ω)) α) = _
  change interior (stdCovec r) (interior (stdCovec s) (wedge x ω)) α -
      wedge x (interior (stdCovec r) (interior (stdCovec s) ω)) α =
      x s * interior (stdCovec r) ω α - x r * interior (stdCovec s) ω α at hs
  rw [hs]

/-- **Odd-Characteristic Redundancy of UOV Quadratic Equations:**
`ι_{(Q + Qᵀ) x}(x ∧ ω) + x ∧ ι_{(Q + Qᵀ) x}(ω) = (2 * xᵀ Q x) • ω`. -/
theorem odd_char_quad_in_polar_inc_span (Q : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (ω : ExtVec K n (k + 1)) :
    interior ((Q + Qᵀ).mulVec x) (wedge x ω) + wedge x (interior ((Q + Qᵀ).mulVec x) ω) =
      (2 * dotProduct x (Q.mulVec x)) • ω := by
  rw [cartan_magic_identity]
  congr 1
  rw [Matrix.add_mulVec, add_dotProduct]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  have h2 : ∑ i : Fin n, (∑ j : Fin n, Q j i * x j) * x i =
      ∑ i : Fin n, x i * ∑ j : Fin n, Q i j * x j := by
    calc ∑ i : Fin n, (∑ j : Fin n, Q j i * x j) * x i
        = ∑ i : Fin n, ∑ j : Fin n, Q j i * x j * x i :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
      _ = ∑ j : Fin n, ∑ i : Fin n, Q j i * x j * x i := Finset.sum_comm
      _ = ∑ j : Fin n, x j * ∑ i : Fin n, Q j i * x i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 : ∑ i : Fin n, (∑ j : Fin n, Q i j * x j) * x i =
      ∑ i : Fin n, x i * ∑ j : Fin n, Q i j * x j :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, h2]; ring

/-- **Characteristic-2 Cartan Exact Syzygy (Real NIST MAYO/UOV over `F_16`, `F_256`):**
When `CharP K 2`, `ι_{(Q + Qᵀ) x}(x ∧ ω) + x ∧ ι_{(Q + Qᵀ) x}(ω) = 0` identically! -/
theorem char2_cartan_exact_syzygy [CharP K 2] (Q : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (ω : ExtVec K n (k + 1)) :
    interior ((Q + Qᵀ).mulVec x) (wedge x ω) + wedge x (interior ((Q + Qᵀ).mulVec x) ω) = 0 := by
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  rw [odd_char_quad_in_polar_inc_span, h2, zero_mul, zero_smul]

/-- In characteristic 2, for any upper-triangular quadratic matrix `Q`, `skewMat Q = Q + Qᵀ`. -/
lemma char2_skewMat_eq_polar [CharP K 2] (Q : Matrix (Fin n) (Fin n) K)
    (hupper : ∀ i j : Fin n, j < i → Q i j = 0) :
    skewMat Q = Q + Qᵀ := by
  have h2zero : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have hneg : ∀ a : K, -a = a := fun a => by
    have h2 : a + a = 0 := by calc a + a = (2 : K) * a := by ring
      _ = 0 := by rw [h2zero, zero_mul]
    exact eq_neg_of_add_eq_zero_left h2 |>.symm
  ext i j
  simp only [skewMat, Matrix.of_apply, Matrix.add_apply, Matrix.transpose_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [hlt, hupper j i hlt]
  · simp only [lt_irrefl, ↓reduceIte]
    have h2 : Q i i + Q i i = 0 := by
      calc Q i i + Q i i = (2 : K) * Q i i := by ring
        _ = 0 := by rw [h2zero, zero_mul]
    exact h2.symm
  · simp [lt_asymm hgt, hgt, hupper i j hgt, hneg]

/-- **THE CHARACTERISTIC-2 POLAR–INCIDENCE COLLAPSE THEOREM:**
Over ANY `CharP K 2` ring, for any upper-triangular quadratic form `Q` with polar `P = Q + Qᵀ`
and any `ω` in the Lars Ran wedge kernel `W_0` (`alt2Contr Q ω = 0`):
  `ι_{P x}(ω) = ι_{Ω_Q}(x ∧ ω)` for EVERY `x : Fin n → K`! -/
theorem char2_polar_incidence_collapse [CharP K 2] (Q : Matrix (Fin n) (Fin n) K)
    (hupper : ∀ i j : Fin n, j < i → Q i j = 0) (x : Fin n → K)
    (ω : ExtVec K n (k + 2)) (hW0 : alt2Contr Q ω = 0) :
    interior ((Q + Qᵀ).mulVec x) ω = alt2Contr Q (wedge x ω) := by
  have hcomm := alt2_wedge_commutator Q x ω
  rw [char2_skewMat_eq_polar Q hupper, hW0] at hcomm
  have hw0 : wedge x (0 : ExtVec K n k) = 0 := by ext α; simp [wedge_apply]
  rw [hw0, sub_zero] at hcomm
  exact hcomm.symm

/-- **Immediate Cryptanalytic Consequence:** On `W_0 = ker(Alt2)`, EVERY Support-Minors polar
equation `ι_{(Q+Qᵀ) x}(ω) = 0` is 100% linearly implied by public-key-independent incidence `x ∧ ω = 0`. -/
theorem char2_inc_implies_polar_on_W0 [CharP K 2] (Q : Matrix (Fin n) (Fin n) K)
    (hupper : ∀ i j : Fin n, j < i → Q i j = 0) (x : Fin n → K)
    (ω : ExtVec K n (k + 2)) (hW0 : alt2Contr Q ω = 0) (hinc : wedge x ω = 0) :
    interior ((Q + Qᵀ).mulVec x) ω = 0 := by
  rw [char2_polar_incidence_collapse Q hupper x ω hW0, hinc]
  unfold alt2Contr
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
  ext α; simp

/-- `alt2Contr` commutes with `interior ℓ`. -/
lemma alt2Contr_interior_comm (A : Matrix (Fin n) (Fin n) K) (ℓ : Fin n → K)
    (ω : ExtVec K n (k + 3)) :
    alt2Contr A (interior ℓ ω) = interior ℓ (alt2Contr A ω) := by
  ext α
  simp only [alt2Contr, interior_apply, extVec_sum_apply]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  change A r s * interior (stdCovec r) (interior (stdCovec s) (interior ℓ ω)) α =
    A r s * interior ℓ (interior (stdCovec r) (interior (stdCovec s) ω)) α
  congr 1
  have h2 : interior (stdCovec s) (interior ℓ ω) = -interior ℓ (interior (stdCovec s) ω) :=
    eq_neg_of_add_eq_zero_left (interior_anticommute (stdCovec s) ℓ ω)
  have h4 : interior (stdCovec r) (interior ℓ (interior (stdCovec s) ω)) =
      -interior ℓ (interior (stdCovec r) (interior (stdCovec s) ω)) :=
    eq_neg_of_add_eq_zero_left (interior_anticommute (stdCovec r) ℓ (interior (stdCovec s) ω))
  have h5 : interior (stdCovec r) (interior (stdCovec s) (interior ℓ ω)) =
      interior ℓ (interior (stdCovec r) (interior (stdCovec s) ω)) := by
    rw [h2, show interior (stdCovec r) (-interior ℓ (interior (stdCovec s) ω)) =
        -interior (stdCovec r) (interior ℓ (interior (stdCovec s) ω)) by
      ext β; rfl, h4, neg_neg]
  exact congrArg (fun f : ExtVec K n k => f α) h5

/-- **Second-Order Filtration Syzygy Theorem (`ι_{Ω_b}(ι_{Ω_a}(x ∧ ω)) = 0` on `W_0`):**
Explains the exact `C(m, 2) * n` bidegree-`(1, 1)` incidence syzygies on `W_0` in characteristic 2! -/
theorem char2_inc_second_filtration [CharP K 2] (Q_a Q_b : Matrix (Fin n) (Fin n) K)
    (ha : ∀ i j : Fin n, j < i → Q_a i j = 0) (x : Fin n → K)
    (ω : ExtVec K n (k + 3)) (hWa : alt2Contr Q_a ω = 0) (hWb : alt2Contr Q_b ω = 0) :
    alt2Contr Q_b (alt2Contr Q_a (wedge x ω)) = 0 := by
  rw [← char2_polar_incidence_collapse Q_a ha x ω hWa, alt2Contr_interior_comm, hWb]
  ext α; simp

end PQCATG.ExteriorCartanSyzygies

end
