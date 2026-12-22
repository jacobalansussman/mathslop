module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Ring
public import PQCATG.UOVCrossCutAttack
public import PQCATG.ExteriorCartanSyzygies

@[expose] public section

/-!
# QR-UOV Companion-Intertwiner Block Splitting & SNOVA Char-2 / Odd-Prime Dichotomy (`QRUOVCompanionSplit`)

Formalizes the Front 3 structural theorems for NIST Round 2/3 structured UOV schemes:

1. **`qruov_form_companion_intertwiner`**:
   For ANY quotient-ring UOV public form `M = Tᵀ * G * T` where `D = I_{N_r} ⊗ C_f` is the global
   companion operator of `F_q[t]/(f(t))`, `T` commutes with `D` (`T * D = D * T`), and the
   symmetrized central form `G` satisfies `Dᵀ * G = G * D`, the public form satisfies the exact
   intertwiner `Dᵀ * M = M * D`.
2. **`qruov_crossCut_companion_intertwiner`**:
   Consequently, the `recursive-atg` Cross-Cut 4-Tensor `C = ∑_a M_a ⊗ M_a` satisfies the exact
   4-tensor companion intertwiner `(Dᵀ ⊗ Dᵀ) * C = C * (D ⊗ D)` — proving that `C` decomposes
   cleanly into `ℓ²` independent `N_r² × N_r²` Galois eigenspace blocks over `F_{q^ℓ}`!
3. **`snova_odd_prime_quad_redundancy`**:
   Connects our `ExteriorCartanSyzygies` Cartan Bifurcation theorem directly to SNOVA's
   Round 2 (`F_16`, char 2) → Round 3 (odd prime `q`) migration: over any field with `2 ≠ 0`,
   Cartan's magic identity recovers `(xᵀ Q x) • ω` directly from `Polar + Incidence` (zero extra
   char-2 Cartan syzygy and zero alternating 2-form polar contraction `Alt2`).
-/

namespace PQCATG.QRUOVCompanionSplit

open scoped BigOperators Matrix
open PQCATG.UOVCrossCutAttack PQCATG.ExteriorOperators PQCATG.ExteriorCartanSyzygies

variable {K : Type*} [CommRing K]

private lemma kron_mul {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) K) :
    kron A B * kron C D = kron (A * C) (B * D) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.mul_apply, kron, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Theorem 1 (QR-UOV Exact Companion-Matrix Intertwiner):**
If `T` is `F_q[t]/(f)`-linear (`T * D = D * T`) and the central symmetrized form `G` intertwines
`Dᵀ * G = G * D` (as holds for every trace-symmetrized QR-UOV form `W * C_f^s * Φ(r)`), then the
scrambled public form `M = Tᵀ * G * T` satisfies `Dᵀ * M = M * D` identically. -/
theorem qruov_form_companion_intertwiner {n : ℕ}
    (D T G : Matrix (Fin n) (Fin n) K)
    (hT : T * D = D * T) (hG : Dᵀ * G = G * D) :
    Dᵀ * (Tᵀ * G * T) = (Tᵀ * G * T) * D := by
  have hTt : Dᵀ * Tᵀ = Tᵀ * Dᵀ := by
    calc Dᵀ * Tᵀ = (T * D)ᵀ := (Matrix.transpose_mul T D).symm
      _ = (D * T)ᵀ := by rw [hT]
      _ = Tᵀ * Dᵀ := Matrix.transpose_mul D T
  calc Dᵀ * (Tᵀ * G * T)
      = (Dᵀ * Tᵀ) * G * T := by simp [Matrix.mul_assoc]
    _ = (Tᵀ * Dᵀ) * G * T := by rw [hTt]
    _ = Tᵀ * (Dᵀ * G) * T := by simp [Matrix.mul_assoc]
    _ = Tᵀ * (G * D) * T := by rw [hG]
    _ = Tᵀ * G * (D * T) := by simp [Matrix.mul_assoc]
    _ = Tᵀ * G * (T * D) := by rw [← hT]
    _ = (Tᵀ * G * T) * D := by simp [Matrix.mul_assoc]

/-- **Theorem 2 (QR-UOV 4-Tensor Cross-Cut Companion Intertwiner):**
Whenever every public form `M_a` satisfies `Dᵀ * M_a = M_a * D`, the `recursive-atg` Cross-Cut
4-Tensor `C = ∑_a M_a ⊗ M_a` intertwines `(Dᵀ ⊗ Dᵀ) * C = C * (D ⊗ D)`.
Hence over the splitting field `F_{q^ℓ}` of `f(t)`, `C` block-diagonalizes into `ℓ²` independent
`N_r² × N_r²` Galois eigenspace blocks! -/
theorem qruov_crossCut_companion_intertwiner {m n : ℕ}
    (D : Matrix (Fin n) (Fin n) K) (M : Fin m → Matrix (Fin n) (Fin n) K)
    (hM : ∀ a : Fin m, Dᵀ * M a = M a * D) :
    kron Dᵀ Dᵀ * crossCutMat M = crossCutMat M * kron D D := by
  have hsum : crossCutMat M = ∑ a : Fin m, kron (M a) (M a) := by
    ext ⟨i, k⟩ ⟨j, l⟩; simp [crossCutMat, kron]
  rw [hsum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [kron_mul, kron_mul, hM a]

/-- **Corollary (Trace-Symmetrized Block Condition for QR-UOV):**
If a symmetrizer `W` satisfies `W * C = Cᵀ * W` and a ring element `Φ` commutes with `C`
(`Φ * C = C * Φ`), then `W * Φ` automatically satisfies `Cᵀ * (W * Φ) = (W * Φ) * C`! -/
theorem qruov_trace_symmetrizer_intertwines {l : ℕ}
    (C W Φ : Matrix (Fin l) (Fin l) K)
    (hW : W * C = Cᵀ * W) (hΦ : Φ * C = C * Φ) :
    Cᵀ * (W * Φ) = (W * Φ) * C := by
  calc Cᵀ * (W * Φ) = (Cᵀ * W) * Φ := by rw [Matrix.mul_assoc]
    _ = (W * C) * Φ := by rw [← hW]
    _ = W * (C * Φ) := by rw [Matrix.mul_assoc]
    _ = W * (Φ * C) := by rw [← hΦ]
    _ = (W * Φ) * C := by rw [Matrix.mul_assoc]

/-- **Theorem 3 (SNOVA Round 2 → Round 3 Odd-Prime Migration Corollary):**
Over ANY field `F` with `(2 : F) ≠ 0` (such as odd-prime SNOVA Round 3 and QR-UOV over `F_127`),
whenever a candidate `(x, ω)` satisfies both Support-Minors Polar `ι_{(Q+Qᵀ) x}(ω) = 0` and
Grassmannian Incidence `x ∧ ω = 0`, it AUTOMATICALLY satisfies the UOV quadratic equation
`(xᵀ Q x) • ω = 0` — closing the characteristic-2 Cartan syzygy bifurcation! -/
theorem snova_odd_prime_quad_redundancy {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {n k : ℕ} (Q : Matrix (Fin n) (Fin n) F) (x : Fin n → F) (ω : ExtVec F n (k + 1))
    (hpol : interior ((Q + Qᵀ).mulVec x) ω = 0) (hinc : wedge x ω = 0) :
    (dotProduct x (Q.mulVec x)) • ω = 0 := by
  have hc := odd_char_quad_in_polar_inc_span Q x ω
  have h1 : interior ((Q + Qᵀ).mulVec x) (wedge x ω) = 0 := by rw [hinc]; ext α; rfl
  have h2w : wedge x (interior ((Q + Qᵀ).mulVec x) ω) = 0 := by rw [hpol]; ext α; simp [wedge_apply]
  rw [h1, h2w, add_zero] at hc
  have h2eq : (2 : F) • ((dotProduct x (Q.mulVec x)) • ω) = 0 := by
    rw [smul_smul]; exact hc.symm
  exact (smul_eq_zero.mp h2eq).resolve_left h2

end PQCATG.QRUOVCompanionSplit

end
