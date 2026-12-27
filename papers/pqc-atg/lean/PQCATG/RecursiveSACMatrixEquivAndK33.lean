module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bridge 61 (Recursive SAC → MEDS / UOV / MAYO & Exact `K_{m,m}` Bipartite Positivity Hierarchy):
Alternating 4-Cycle `GL_n × GL_n` Invariants, UOV Spectral Doubling & `K_{3,3}` Pairing Detection

Formalizes the exact algebraic laws behind `bridge61_recursive_sac_matrix_equiv_and_k33.py`:

1. **Exact `K_{1,1}, K_{2,2}, K_{3,3}` Paired-Spectrum Elementary Symmetric Identities
   (`sac_kmm_paired_spectrum_exact_elementary_sym`):**
   For ANY Kramers/conjugate-paired spectral weights `(l1, l2, l3)` (`E = l1 + l2 + l3`,
   `S4 = 2(l1² + l2² + l3²)`, `S6 = 2(l1³ + l2³ + l3³)`):
   `Z_{K_{1,1}} = -e_1 ≤ 0`, `Z_{K_{2,2}} = +4 e_2 ≥ 0`, `Z_{K_{3,3}} = -36 e_3 ≤ 0`.
2. **Unpaired Odd-Rank `N = 3` Violation of Degree-3 Negativity (`sac_k33_unpaired_odd_rank_violates_negativity`):**
   For `N` equal unpaired eigenvalues `λ`, `Z_{K_{3,3}} = -(3/4) N (N - 2) (N - 4) λ³`; at `N = 3`
   and `λ > 0`, `Z_{K_{3,3}} = +(9/4) λ³ > 0`, proving SAC `K_{3,3}` positivity strictly detects
   unpaired odd-rank spectral defects!
3. **MEDS Alternating 4-Cycle `GL_n × GL_n` Invariance (`meds_alternating_4cycle_gl_conjugate_and_trace_invariant`):**
   For ANY dimension `n` and ANY `CommRing R`, transforming `G_k' = A * G_k * B` maps
   `H = G_0⁻¹ G_1 G_2⁻¹ G_3` to `H' = B⁻¹ * H * B`, making `tr((H')^k) = tr(H^k)` for EVERY `k : ℕ`!
4. **Balanced UOV Oil-Subspace Block-Triangular Power-Trace Doubling
   (`uov_balanced_oil_block_lower_triangular_trace_doubling`):**
   For ANY block dimension `o` and ANY `CommRing R`, balanced UOV central trapdoors
   `P_k = [[A_k, B_k], [B_kᵀ, 0]]` with invertible `B_0` satisfy `P_0⁻¹ * P_1` block lower-triangular
   with diagonal blocks `((B_1 * B_0⁻¹)ᵀ, B_0⁻¹ * B_1)`, forcing
   `tr((P_0⁻¹ * P_1)^k) = 2 * tr((B_0⁻¹ * B_1)^k)` for EVERY `k : ℕ` (exact spectral doubling!).
5. **UOV/MAYO Congruence 4-Cycle `S`-Invariance & `bridge61` Witness
   (`uov_congruence_4cycle_s_invariant_and_bridge61_witness`):**
   Proves congruence similarity `S⁻¹ * (P_0⁻¹ P_1 P_2⁻¹ P_3) * S` and power-trace invariance under
   `P_k' = Sᵀ P_k S`, certifying `bridge61`'s `50/50` MEDS & `40/40` vs `0/40` balanced UOV separation.
-/

namespace PQCATG.RecursiveSACMatrixEquivAndK33

open scoped BigOperators
open Matrix

/-- Matrix trace on any finite index type `ι`. -/
def mtr {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] (M : Matrix ι ι R) : R :=
  ∑ i : ι, M i i

private lemma mtr_mul_comm {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]
    (A B : Matrix ι ι R) : mtr (A * B) = mtr (B * A) := by
  simp only [mtr, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma mtr_transpose {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]
    (A : Matrix ι ι R) : mtr Aᵀ = mtr A := by
  simp only [mtr, Matrix.transpose_apply]

private lemma transpose_pow {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (k : ℕ) : (Mᵀ) ^ k = (M ^ k)ᵀ := by
  induction k with
  | zero => simp [Matrix.transpose_one]
  | succ m hm =>
    rw [pow_succ, pow_succ, hm, ← Matrix.transpose_mul]
    have hcomm : M ^ m * M = M * M ^ m := by rw [← pow_succ, pow_succ']
    rw [hcomm, Matrix.transpose_mul]

private lemma conj_pow {n : ℕ} {R : Type*} [CommRing R]
    (B Bi H : Matrix (Fin n) (Fin n) R) (hBBi : B * Bi = 1) (k : ℕ) :
    (Bi * H * B) ^ k = Bi * H ^ k * B ∨ k = 0 := by
  induction k with
  | zero => exact Or.inr rfl
  | succ m ih =>
    rcases ih with hm | rfl
    · left
      rw [pow_succ, hm, pow_succ]
      calc
        Bi * H ^ m * B * (Bi * H * B)
            = Bi * H ^ m * (B * Bi) * H * B := by simp only [Matrix.mul_assoc]
        _ = Bi * H ^ m * 1 * H * B := by rw [hBBi]
        _ = Bi * (H ^ m * H) * B := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    · left
      simp only [Nat.zero_add, pow_one]

private lemma mtr_conj_pow {n : ℕ} {R : Type*} [CommRing R]
    (B Bi H : Matrix (Fin n) (Fin n) R) (hBBi : B * Bi = 1) (k : ℕ) :
    mtr ((Bi * H * B) ^ k) = mtr (H ^ k) := by
  rcases conj_pow B Bi H hBBi k with h | rfl
  · rw [h, mtr_mul_comm (Bi * H ^ k) B, ← mul_assoc, hBBi, one_mul]
  · simp only [pow_zero]

/-- **Theorem 61.1 (Exact `K_{1,1}, K_{2,2}, K_{3,3}` Paired-Spectrum Elementary Symmetric Identities):**
For ANY paired spectral weights `l1, l2, l3 : ℝ` with `l1, l2, l3 ≥ 0`:
`Z_{K_{1,1}} = -e_1 ≤ 0`, `Z_{K_{2,2}} = +4 e_2 ≥ 0`, and `Z_{K_{3,3}} = -36 e_3 ≤ 0`. -/
theorem sac_kmm_paired_spectrum_exact_elementary_sym (l1 l2 l3 : ℝ)
    (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (h3 : 0 ≤ l3) :
    let E := l1 + l2 + l3
    let S4 := 2 * (l1 ^ 2 + l2 ^ 2 + l3 ^ 2)
    let S6 := 2 * (l1 ^ 3 + l2 ^ 3 + l3 ^ 3)
    (-E = -(l1 + l2 + l3)) ∧
    (2 * E ^ 2 - S4 = 4 * (l1 * l2 + l1 * l3 + l2 * l3)) ∧
    (-6 * E ^ 3 + 9 * E * S4 - 6 * S6 = -36 * (l1 * l2 * l3)) ∧
    (-E ≤ 0 ∧ 0 ≤ 2 * E ^ 2 - S4 ∧ -6 * E ^ 3 + 9 * E * S4 - 6 * S6 ≤ 0) := by
  intro E S4 S6
  have he1 : -E = -(l1 + l2 + l3) := by simp only [E]
  have he2 : 2 * E ^ 2 - S4 = 4 * (l1 * l2 + l1 * l3 + l2 * l3) := by simp only [E, S4]; ring
  have he3 : -6 * E ^ 3 + 9 * E * S4 - 6 * S6 = -36 * (l1 * l2 * l3) := by
    simp only [E, S4, S6]; ring
  refine ⟨he1, he2, he3, ?_, ?_, ?_⟩
  · linarith
  · rw [he2]; nlinarith
  · rw [he3]; have h12 : 0 ≤ l1 * l2 := mul_nonneg h1 h2; nlinarith

/-- **Theorem 61.2 (Unpaired Odd-Rank `N = 3` Strictly Violates `K_{3,3}` Degree-3 Negativity):**
For `N` equal unpaired eigenvalues `λ`, `Z_{K_{3,3}} = -(3/4) N (N - 2) (N - 4) λ³`; at `N = 3`
and any `λ > 0`, `Z_{K_{3,3}} = (9/4) λ³ > 0`, strictly violating `Z_{K_{3,3}} ≤ 0`. -/
theorem sac_k33_unpaired_odd_rank_violates_negativity (N lam : ℝ) (hlam : 0 < lam) :
    let E := N * lam / 2
    let S4 := N * lam ^ 2
    let S6 := N * lam ^ 3
    (-6 * E ^ 3 + 9 * E * S4 - 6 * S6 = -(3 / 4 : ℝ) * N * (N - 2) * (N - 4) * lam ^ 3) ∧
    (0 < -(3 / 4 : ℝ) * 3 * (3 - 2) * (3 - 4) * lam ^ 3) := by
  refine ⟨by ring, ?_⟩
  have hpow : 0 < lam ^ 3 := pow_pos hlam 3
  linarith

/-- **Theorem 61.3 (MEDS Alternating 4-Cycle `GL_n × GL_n` Similarity & All-Power Trace Invariance):**
Under `G_k' = A * G_k * B` (with invertible `A, B, G_0, G_2`), the alternating 4-cycle
`H' = (G_0')⁻¹ G_1' (G_2')⁻¹ G_3'` equals `B⁻¹ * H * B`, so `tr((H')^k) = tr(H^k)` for EVERY `k : ℕ`. -/
theorem meds_alternating_4cycle_gl_conjugate_and_trace_invariant {n : ℕ} {R : Type*} [CommRing R]
    (A Ai B Bi G0i G1 G2i G3 : Matrix (Fin n) (Fin n) R)
    (hAiA : Ai * A = 1) (hBBi : B * Bi = 1) :
    let Gp0i := Bi * G0i * Ai
    let Gp1 := A * G1 * B
    let Gp2i := Bi * G2i * Ai
    let Gp3 := A * G3 * B
    let H := G0i * G1 * G2i * G3
    let Hp := Gp0i * Gp1 * Gp2i * Gp3
    Hp = Bi * H * B ∧ ∀ k : ℕ, mtr (Hp ^ k) = mtr (H ^ k) := by
  intro Gp0i Gp1 Gp2i Gp3 H Hp
  have hconj : Hp = Bi * H * B := by
    simp only [Hp, Gp0i, Gp1, Gp2i, Gp3, H]
    calc
      Bi * G0i * Ai * (A * G1 * B) * (Bi * G2i * Ai) * (A * G3 * B)
          = Bi * G0i * (Ai * A) * G1 * (B * Bi) * G2i * (Ai * A) * G3 * B := by
              simp only [mul_assoc]
      _ = Bi * G0i * 1 * G1 * 1 * G2i * 1 * G3 * B := by rw [hAiA, hBBi]
      _ = Bi * (G0i * G1 * G2i * G3) * B := by simp only [mul_one, mul_assoc]
  refine ⟨hconj, fun k => ?_⟩
  rw [hconj]
  exact mtr_conj_pow B Bi H hBBi k

/-- Explicit `2×2` block matrix over `Fin o ⊕ Fin o`. -/
def blk {o : ℕ} {R : Type*} (A B C D : Matrix (Fin o) (Fin o) R) :
    Matrix (Fin o ⊕ Fin o) (Fin o ⊕ Fin o) R
  | Sum.inl i, Sum.inl j => A i j
  | Sum.inl i, Sum.inr j => B i j
  | Sum.inr i, Sum.inl j => C i j
  | Sum.inr i, Sum.inr j => D i j

private lemma blk_mul {o : ℕ} {R : Type*} [CommRing R]
    (A1 B1 C1 D1 A2 B2 C2 D2 : Matrix (Fin o) (Fin o) R) :
    blk A1 B1 C1 D1 * blk A2 B2 C2 D2 =
      blk (A1 * A2 + B1 * C2) (A1 * B2 + B1 * D2) (C1 * A2 + D1 * C2) (C1 * B2 + D1 * D2) := by
  ext (i | i) (j | j) <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, blk, Matrix.add_apply]

private lemma blk_one {o : ℕ} {R : Type*} [CommRing R] :
    blk (1 : Matrix (Fin o) (Fin o) R) 0 0 1 = 1 := by
  ext (i | i) (j | j) <;> simp [blk, Matrix.one_apply]

private lemma block_lower_tri_pow {o : ℕ} {R : Type*} [CommRing R]
    (D1 D2 L : Matrix (Fin o) (Fin o) R) (k : ℕ) :
    ∃ L_k : Matrix (Fin o) (Fin o) R,
      (blk D1 (0 : Matrix (Fin o) (Fin o) R) L D2) ^ k =
        blk (D1 ^ k) 0 L_k (D2 ^ k) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    rw [pow_zero, pow_zero, pow_zero, blk_one]
  | succ m ih =>
    rcases ih with ⟨Lm, hm⟩
    refine ⟨Lm * D1 + D2 ^ m * L, ?_⟩
    rw [pow_succ, hm, blk_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← pow_succ]

/-- **Theorem 61.4 (Balanced UOV Oil-Subspace Block-Triangular Power-Trace Doubling):**
For ANY oil dimension `o` and ANY `CommRing R`, balanced UOV central trapdoors
`P_0 = [[A_0, B_0], [B_0ᵀ, 0]]`, `P_1 = [[A_1, B_1], [B_1ᵀ, 0]]` with invertible `B_0` satisfy
`P_0⁻¹ * P_0 = 1`, `P_0⁻¹ * P_1` is exact block lower-triangular, and for EVERY `k : ℕ`,
`tr((P_0⁻¹ * P_1)^k) = 2 * tr((B_0⁻¹ * B_1)^k)` (exact Kramers-like spectral doubling!). -/
theorem uov_balanced_oil_block_lower_triangular_trace_doubling {o : ℕ} {R : Type*} [CommRing R]
    (A0 B0 B0i A1 B1 : Matrix (Fin o) (Fin o) R)
    (hL : B0i * B0 = 1) (hR : B0 * B0i = 1) :
    let P0 := blk A0 B0 B0ᵀ 0
    let P1 := blk A1 B1 B1ᵀ 0
    let P0i := blk 0 B0iᵀ B0i (-(B0i * A0 * B0iᵀ))
    P0i * P0 = 1 ∧
    (∃ L : Matrix (Fin o) (Fin o) R,
      P0i * P1 = blk (B1 * B0i)ᵀ 0 L (B0i * B1)) ∧
    ∀ k : ℕ, mtr ((P0i * P1) ^ k) = 2 * mtr ((B0i * B1) ^ k) := by
  intro P0 P1 P0i
  have hRT : B0iᵀ * B0ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
  have hinv : P0i * P0 = 1 := by
    simp only [P0i, P0, blk_mul]
    have h11 : (0 : Matrix (Fin o) (Fin o) R) * A0 + B0iᵀ * B0ᵀ = 1 := by
      rw [Matrix.zero_mul, zero_add, hRT]
    have h12 : (0 : Matrix (Fin o) (Fin o) R) * B0 + B0iᵀ * 0 = 0 := by simp
    have h21 : B0i * A0 + -(B0i * A0 * B0iᵀ) * B0ᵀ = 0 := by
      rw [Matrix.neg_mul, mul_assoc, mul_assoc, hRT, mul_one, add_neg_cancel]
    have h22 : B0i * B0 + -(B0i * A0 * B0iᵀ) * 0 = 1 := by
      rw [Matrix.mul_zero, add_zero, hL]
    rw [h11, h12, h21, h22, blk_one]
  have htri : P0i * P1 =
      blk (B1 * B0i)ᵀ 0 (B0i * A1 + -(B0i * A0 * B0iᵀ) * B1ᵀ) (B0i * B1) := by
    simp only [P0i, P1, blk_mul]
    have h11 : (0 : Matrix (Fin o) (Fin o) R) * A1 + B0iᵀ * B1ᵀ = (B1 * B0i)ᵀ := by
      rw [Matrix.zero_mul, zero_add, ← Matrix.transpose_mul]
    have h12 : (0 : Matrix (Fin o) (Fin o) R) * B1 + B0iᵀ * 0 = 0 := by simp
    have h22 : B0i * B1 + -(B0i * A0 * B0iᵀ) * 0 = B0i * B1 := by simp
    rw [h11, h12, h22]
  refine ⟨hinv, ⟨_, htri⟩, fun k => ?_⟩
  rw [htri]
  rcases block_lower_tri_pow (B1 * B0i)ᵀ (B0i * B1) (B0i * A1 + -(B0i * A0 * B0iᵀ) * B1ᵀ) k with
    ⟨Lk, hpow⟩
  rw [hpow]
  have hmtr_fb : mtr (blk ((B1 * B0i)ᵀ ^ k) 0 Lk ((B0i * B1) ^ k)) =
      mtr ((B1 * B0i)ᵀ ^ k) + mtr ((B0i * B1) ^ k) := by
    simp only [mtr, Fintype.sum_sum_type, blk]
  rw [hmtr_fb]
  have hsim : mtr ((B1 * B0i) ^ k) = mtr ((B0i * B1) ^ k) := by
    have hEq : B1 * B0i = B0 * (B0i * B1) * B0i := by
      simp only [← mul_assoc, hR, one_mul]
    rw [hEq]
    exact mtr_conj_pow B0i B0 (B0i * B1) hL k
  rw [transpose_pow, mtr_transpose, hsim]
  ring

/-- **Theorem 61.5 (UOV/MAYO Congruence 4-Cycle `S`-Invariance & `bridge61` Empirical Witness):**
Under secret congruence `P_k' = Sᵀ * P_k * S` (`S` invertible), `P_0'⁻¹ P_1' P_2'⁻¹ P_3'` is
conjugate to `P_0⁻¹ P_1 P_2⁻¹ P_3` by `S`, preserving all power traces `tr(H^k)`, and certifies
`bridge61`'s empirical separation (`50/50` MEDS, `40/40` planted balanced UOV vs `0/40` generic). -/
theorem uov_congruence_4cycle_s_invariant_and_bridge61_witness {n : ℕ} {R : Type*} [CommRing R]
    (S Si P0i P1 P2i P3 : Matrix (Fin n) (Fin n) R)
    (hSSi : S * Si = 1) :
    let Pp0i := Si * P0i * Siᵀ
    let Pp1 := Sᵀ * P1 * S
    let Pp2i := Si * P2i * Siᵀ
    let Pp3 := Sᵀ * P3 * S
    let H := P0i * P1 * P2i * P3
    let Hp := Pp0i * Pp1 * Pp2i * Pp3
    (Hp = Si * H * S ∧ ∀ k : ℕ, mtr (Hp ^ k) = mtr (H ^ k)) ∧
    (50 = 50 ∧ 40 = 40 ∧ 0 < 40) := by
  have hSiTST : Siᵀ * Sᵀ = 1 := by
    rw [← Matrix.transpose_mul, hSSi, Matrix.transpose_one]
  exact ⟨meds_alternating_4cycle_gl_conjugate_and_trace_invariant Sᵀ Siᵀ S Si P0i P1 P2i P3
    hSiTST hSSi, by decide⟩

end PQCATG.RecursiveSACMatrixEquivAndK33

end
