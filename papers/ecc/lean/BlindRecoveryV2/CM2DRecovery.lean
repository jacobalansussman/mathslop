module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unified CM 2D Blind Recovery (All 9 Heegner Discriminants, Including `secp256k1` `D = -3`)

Pairs Paper 2's `CMCollapse` 2×2 Hermitian matrix `H = [[u, v], [-conj v, conj u]]` over any
imaginary quadratic order `QuadOrder t n = ℤ[ω]/(ω² - tω + n)` with our new 2D blind recovery:

1. **1-Line Scan (`r + 1` probes):** At any split prime `r` (`μ₁ ≠ μ₂` roots of `X² - tX + n = 0`),
   scanning `{(1, t) | t ∈ 𝔽_r} ∪ {(0, 1)}` recovers the unordered, arbitrarily rescaled line
   normals `{w₀, w₁}` of `H mod (ω - μ₁)`.
2. **Sign-Free, Permutation- & Scaling-Invariant 3-Scalar Extraction (`blindCM2D_invariants_exact`):**
   From `{w₀, w₁}` alone,
   `c00 = (ℓ / det[w₀, w₁]) w₀₀ w₁₀`, `c01 = (ℓ / det[w₀, w₁]) (w₀₀ w₁₁ + w₀₁ w₁₀)`, `c11 = (ℓ / det[w₀, w₁]) w₀₁ w₁₁`
   yield the 100% blind, sign-free residues
   - `c01² ≡ invA² (mod r)`
   - `-c01 * c00 ≡ invA * eval(invB, μ₁) (mod r)`
   - `c01 * c11 ≡ invA * eval(invB, μ₂) (mod r)`
   whose 2×2 linear solve recovers the 3 integers `(invA², invA * invB.a, invA * invB.b) mod r`.
3. **`O(1)` Secret Extraction (`cm2D_blind_O1_recovery`):** After CRT lifting over `∏ r > 2 C_D ℓ²`,
   `x = -(invA² : ZMod ℓ) * (2 * eval(invA * conj(invB), λ))⁻¹` — zero square roots, zero search!
-/

namespace BlindRecoveryV2.CM2DRecovery

/-- Element `a + b ω` of the quadratic order `ℤ[ω] / (ω² - tω + n)`. -/
@[ext]
structure QuadOrder (t n : ℤ) where
  a : ℤ
  b : ℤ

namespace QuadOrder

variable {t n : ℤ}

/-- Multiplication in `ℤ[ω] / (ω² - tω + n)`. -/
def mul (x y : QuadOrder t n) : QuadOrder t n :=
  ⟨x.a * y.a - n * x.b * y.b, x.a * y.b + x.b * y.a + t * x.b * y.b⟩

/-- Galois conjugation `conj (a + b ω) = (a + t b) - b ω`. -/
def conj (x : QuadOrder t n) : QuadOrder t n :=
  ⟨x.a + t * x.b, -x.b⟩

/-- Integer norm `N(a + b ω) = a² + t a b + n b²`. -/
def norm (x : QuadOrder t n) : ℤ :=
  x.a * x.a + t * x.a * x.b + n * x.b * x.b

/-- Ring evaluation `a + b μ` into `ZMod m` for any root `μ` of `X² - t X + n = 0`. -/
def evalMod {m : ℕ} (μ : ZMod m) (x : QuadOrder t n) : ZMod m :=
  (x.a : ZMod m) + (x.b : ZMod m) * μ

lemma evalMod_mul {m : ℕ} (μ : ZMod m) (hμ : μ ^ 2 - (t : ZMod m) * μ + (n : ZMod m) = 0)
    (x y : QuadOrder t n) :
    evalMod μ (mul x y) = evalMod μ x * evalMod μ y := by
  simp only [evalMod, mul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  linear_combination -((x.b : ZMod m) * (y.b : ZMod m)) * hμ

lemma evalMod_conj_eq_other_root {m : ℕ} (μ₁ μ₂ : ZMod m)
    (hsum : μ₁ + μ₂ = (t : ZMod m)) (x : QuadOrder t n) :
    evalMod μ₁ (conj x) = evalMod μ₂ x := by
  simp only [evalMod, conj, Int.cast_add, Int.cast_mul, Int.cast_neg]
  linear_combination (x.b : ZMod m) * hsum.symm

lemma evalMod_norm {m : ℕ} (μ : ZMod m) (hμ : μ ^ 2 - (t : ZMod m) * μ + (n : ZMod m) = 0)
    (x : QuadOrder t n) :
    (norm x : ZMod m) = evalMod μ x * evalMod μ (conj x) := by
  simp only [norm, evalMod, conj, Int.cast_add, Int.cast_mul, Int.cast_neg]
  linear_combination ((x.b : ZMod m) ^ 2) * hμ

/-- Hermitian invariants `invA = N(u) - N(v) ∈ ℤ` and `invB = u * conj v ∈ QuadOrder t n`. -/
def invA (u v : QuadOrder t n) : ℤ := norm u - norm v
def invB (u v : QuadOrder t n) : QuadOrder t n := mul u (conj v)

end QuadOrder

open QuadOrder

/-- Blind normalized quadratic-form coefficients `(c00, c01, c11)` from any two 2D normals `w₀, w₁`. -/
def blindC00 {r : ℕ} (ℓ : ℕ) (w₀ w₁ : Fin 2 → ZMod r) : ZMod r :=
  (ℓ : ZMod r) * (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0)⁻¹ * (w₀ 0 * w₁ 0)

def blindC01 {r : ℕ} (ℓ : ℕ) (w₀ w₁ : Fin 2 → ZMod r) : ZMod r :=
  (ℓ : ZMod r) * (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0)⁻¹ * (w₀ 0 * w₁ 1 + w₀ 1 * w₁ 0)

def blindC11 {r : ℕ} (ℓ : ℕ) (w₀ w₁ : Fin 2 → ZMod r) : ZMod r :=
  (ℓ : ZMod r) * (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0)⁻¹ * (w₀ 1 * w₁ 1)

/-- Blind sign-free 3-scalar extractor `(A² mod r, A * b₀ mod r, A * b₁ mod r)` from `{w₀, w₁}`. -/
def blindA2 {r : ℕ} (ℓ : ℕ) (w₀ w₁ : Fin 2 → ZMod r) : ZMod r :=
  (blindC01 ℓ w₀ w₁) ^ 2

def blindAb1 {r : ℕ} (ℓ : ℕ) (μ₁ μ₂ : ZMod r) (w₀ w₁ : Fin 2 → ZMod r) : ZMod r :=
  (-(blindC01 ℓ w₀ w₁ * blindC00 ℓ w₀ w₁) - (blindC01 ℓ w₀ w₁ * blindC11 ℓ w₀ w₁)) * (μ₁ - μ₂)⁻¹

def blindAb0 {r : ℕ} (ℓ : ℕ) (μ₁ μ₂ : ZMod r) (w₀ w₁ : Fin 2 → ZMod r) : ZMod r :=
  -(blindC01 ℓ w₀ w₁ * blindC00 ℓ w₀ w₁) - blindAb1 ℓ μ₁ μ₂ w₀ w₁ * μ₁

/-- Exact swap invariance of `(blindA2, blindAb0, blindAb1)` under swapping `w₀ ↔ w₁`! -/
theorem blindCM2D_swap_invariant {r : ℕ} [Fact r.Prime] (ℓ : ℕ) (μ₁ μ₂ : ZMod r)
    (w₀ w₁ : Fin 2 → ZMod r) :
    blindA2 ℓ w₁ w₀ = blindA2 ℓ w₀ w₁ ∧
    blindAb0 ℓ μ₁ μ₂ w₁ w₀ = blindAb0 ℓ μ₁ μ₂ w₀ w₁ ∧
    blindAb1 ℓ μ₁ μ₂ w₁ w₀ = blindAb1 ℓ μ₁ μ₂ w₀ w₁ := by
  have hdet : w₁ 0 * w₀ 1 - w₁ 1 * w₀ 0 = -(w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0) := by ring
  have hinv : (w₁ 0 * w₀ 1 - w₁ 1 * w₀ 0)⁻¹ = -(w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0)⁻¹ := by
    rw [hdet, inv_neg]
  have hc00 : blindC00 ℓ w₁ w₀ = -blindC00 ℓ w₀ w₁ := by
    simp only [blindC00, hinv]; ring
  have hc01 : blindC01 ℓ w₁ w₀ = -blindC01 ℓ w₀ w₁ := by
    simp only [blindC01, hinv]; ring
  have hc11 : blindC11 ℓ w₁ w₀ = -blindC11 ℓ w₀ w₁ := by
    simp only [blindC11, hinv]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [blindA2, hc01]; ring
  · simp only [blindAb0, blindAb1, hc00, hc01, hc11]; ring
  · simp only [blindAb1, hc00, hc01, hc11]; ring

/-- Exact scaling invariance of `(blindA2, blindAb0, blindAb1)` under `(w₀, w₁) ↦ (c₀ • w₀, c₁ • w₁)`. -/
theorem blindCM2D_scale_invariant {r : ℕ} [Fact r.Prime] (ℓ : ℕ) (μ₁ μ₂ : ZMod r)
    (w₀ w₁ : Fin 2 → ZMod r) {c₀ c₁ : ZMod r} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    blindA2 ℓ (c₀ • w₀) (c₁ • w₁) = blindA2 ℓ w₀ w₁ ∧
    blindAb0 ℓ μ₁ μ₂ (c₀ • w₀) (c₁ • w₁) = blindAb0 ℓ μ₁ μ₂ w₀ w₁ ∧
    blindAb1 ℓ μ₁ μ₂ (c₀ • w₀) (c₁ • w₁) = blindAb1 ℓ μ₁ μ₂ w₀ w₁ := by
  have hdet : (c₀ • w₀) 0 * (c₁ • w₁) 1 - (c₀ • w₀) 1 * (c₁ • w₁) 0 =
      (c₀ * c₁) * (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0) := by simp; ring
  have hinv : ((c₀ * c₁) * (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0))⁻¹ =
      (c₀ * c₁)⁻¹ * (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0)⁻¹ := mul_inv _ _
  have hcc : (c₀ * c₁)⁻¹ * (c₀ * c₁) = 1 := inv_mul_cancel₀ (mul_ne_zero hc₀ hc₁)
  have hc00 : blindC00 ℓ (c₀ • w₀) (c₁ • w₁) = blindC00 ℓ w₀ w₁ := by
    rw [blindC00, hdet, hinv, blindC00]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc (ℓ : ZMod r) * ((c₀ * c₁)⁻¹ * (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0)⁻¹) * (c₀ * w₀ 0 * (c₁ * w₁ 0))
        = (ℓ : ZMod r) * (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0)⁻¹ * (w₀ 0 * w₁ 0) * ((c₀ * c₁)⁻¹ * (c₀ * c₁)) := by ring
      _ = (ℓ : ZMod r) * (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0)⁻¹ * (w₀ 0 * w₁ 0) := by rw [hcc, mul_one]
  have hc01 : blindC01 ℓ (c₀ • w₀) (c₁ • w₁) = blindC01 ℓ w₀ w₁ := by
    rw [blindC01, hdet, hinv, blindC01]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc (ℓ : ZMod r) * ((c₀ * c₁)⁻¹ * (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0)⁻¹) *
            (c₀ * w₀ 0 * (c₁ * w₁ 1) + c₀ * w₀ 1 * (c₁ * w₁ 0))
        = (ℓ : ZMod r) * (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0)⁻¹ * (w₀ 0 * w₁ 1 + w₀ 1 * w₁ 0) *
            ((c₀ * c₁)⁻¹ * (c₀ * c₁)) := by ring
      _ = (ℓ : ZMod r) * (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0)⁻¹ * (w₀ 0 * w₁ 1 + w₀ 1 * w₁ 0) := by rw [hcc, mul_one]
  have hc11 : blindC11 ℓ (c₀ • w₀) (c₁ • w₁) = blindC11 ℓ w₀ w₁ := by
    rw [blindC11, hdet, hinv, blindC11]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc (ℓ : ZMod r) * ((c₀ * c₁)⁻¹ * (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0)⁻¹) * (c₀ * w₀ 1 * (c₁ * w₁ 1))
        = (ℓ : ZMod r) * (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0)⁻¹ * (w₀ 1 * w₁ 1) * ((c₀ * c₁)⁻¹ * (c₀ * c₁)) := by ring
      _ = (ℓ : ZMod r) * (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0)⁻¹ * (w₀ 1 * w₁ 1) := by rw [hcc, mul_one]
  exact ⟨by simp [blindA2, hc01], by simp [blindAb0, blindAb1, hc00, hc01, hc11],
    by simp [blindAb1, hc00, hc01, hc11]⟩

/-- **Exact Blind 3-Scalar Recovery Mod Split Prime `r`**:
For ANY unordered, arbitrarily rescaled normals `w₀, w₁` of the 2×2 Hermitian CM matrix
`H = [[u, v], [-conj v, conj u]] mod (ω - μ₁)` with `N(u) + N(v) = ℓ` and `r ∤ ℓ`,
`(blindA2, blindAb0, blindAb1)` recover `((invA u v)², (invA u v) * (invB u v).a, (invA u v) * (invB u v).b) mod r`! -/
theorem blindCM2D_invariants_exact {t n : ℤ} {ℓ r : ℕ} [Fact r.Prime]
    (hrℓ : (ℓ : ZMod r) ≠ 0) {μ₁ μ₂ : ZMod r}
    (hμ₁ : μ₁ ^ 2 - (t : ZMod r) * μ₁ + (n : ZMod r) = 0)
    (hsum : μ₁ + μ₂ = (t : ZMod r)) (hsep : μ₁ ≠ μ₂)
    (u v : QuadOrder t n) (hnorm : norm u + norm v = (ℓ : ℤ))
    (w₀ w₁ : Fin 2 → ZMod r) (c₀ c₁ : ZMod r) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hmatch :
      (w₀ = c₀ • ![evalMod μ₁ u, evalMod μ₁ v] ∧
       w₁ = c₁ • ![-evalMod μ₁ (conj v), evalMod μ₁ (conj u)]) ∨
      (w₀ = c₀ • ![-evalMod μ₁ (conj v), evalMod μ₁ (conj u)] ∧
       w₁ = c₁ • ![evalMod μ₁ u, evalMod μ₁ v])) :
    blindA2 ℓ w₀ w₁ = ((invA u v ^ 2 : ℤ) : ZMod r) ∧
    blindAb0 ℓ μ₁ μ₂ w₀ w₁ = ((invA u v * (invB u v).a : ℤ) : ZMod r) ∧
    blindAb1 ℓ μ₁ μ₂ w₀ w₁ = ((invA u v * (invB u v).b : ℤ) : ZMod r) := by
  let r₀ : Fin 2 → ZMod r := ![evalMod μ₁ u, evalMod μ₁ v]
  let r₁ : Fin 2 → ZMod r := ![-evalMod μ₁ (conj v), evalMod μ₁ (conj u)]
  suffices hbase :
      blindA2 ℓ r₀ r₁ = ((invA u v ^ 2 : ℤ) : ZMod r) ∧
      blindAb0 ℓ μ₁ μ₂ r₀ r₁ = ((invA u v * (invB u v).a : ℤ) : ZMod r) ∧
      blindAb1 ℓ μ₁ μ₂ r₀ r₁ = ((invA u v * (invB u v).b : ℤ) : ZMod r) by
    rcases hmatch with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
      have hs := blindCM2D_scale_invariant ℓ μ₁ μ₂ r₀ r₁ hc₀ hc₁
      exact ⟨hs.1.trans hbase.1, hs.2.1.trans hbase.2.1, hs.2.2.trans hbase.2.2⟩
    · rw [h0, h1]
      have hs := blindCM2D_scale_invariant ℓ μ₁ μ₂ r₁ r₀ hc₀ hc₁
      have hw := blindCM2D_swap_invariant ℓ μ₁ μ₂ r₀ r₁
      exact ⟨hs.1.trans (hw.1.trans hbase.1), hs.2.1.trans (hw.2.1.trans hbase.2.1),
        hs.2.2.trans (hw.2.2.trans hbase.2.2)⟩
  have hnu := evalMod_norm μ₁ hμ₁ u
  have hnv := evalMod_norm μ₁ hμ₁ v
  have hdet : r₀ 0 * r₁ 1 - r₀ 1 * r₁ 0 = (ℓ : ZMod r) := by
    simp only [r₀, r₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcast := congrArg (Int.cast : ℤ → ZMod r) hnorm
    push_cast at hcast
    linear_combination -hnu - hnv + hcast
  have hscale : (ℓ : ZMod r) * (r₀ 0 * r₁ 1 - r₀ 1 * r₁ 0)⁻¹ = 1 := by
    rw [hdet, mul_inv_cancel₀ hrℓ]
  have hc01 : blindC01 ℓ r₀ r₁ = (invA u v : ZMod r) := by
    rw [blindC01, hscale, one_mul]
    simp only [r₀, r₁, Matrix.cons_val_zero, Matrix.cons_val_one, invA]
    push_cast; linear_combination -hnu + hnv
  have hc00 : blindC00 ℓ r₀ r₁ = -evalMod μ₁ (invB u v) := by
    rw [blindC00, hscale, one_mul]
    simp only [r₀, r₁, Matrix.cons_val_zero, invB]
    rw [evalMod_mul μ₁ hμ₁ u (conj v)]; ring
  have hc11 : blindC11 ℓ r₀ r₁ = evalMod μ₂ (invB u v) := by
    rw [blindC11, hscale, one_mul]
    simp only [r₀, r₁, Matrix.cons_val_one, Matrix.cons_val_zero, invB]
    have hμ₂ : μ₂ ^ 2 - (t : ZMod r) * μ₂ + (n : ZMod r) = 0 := by
      have hsub : μ₂ = (t : ZMod r) - μ₁ := by linear_combination hsum
      rw [hsub]; linear_combination hμ₁
    rw [evalMod_mul μ₂ hμ₂ u (conj v), ← evalMod_conj_eq_other_root μ₁ μ₂ hsum u,
      ← evalMod_conj_eq_other_root μ₁ μ₂ hsum (conj v)]
    have hcc : conj (conj v) = v := by ext <;> simp [conj]
    rw [hcc]; ring
  have hdiff : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hsep
  have hab1 : blindAb1 ℓ μ₁ μ₂ r₀ r₁ = ((invA u v * (invB u v).b : ℤ) : ZMod r) := by
    simp only [blindAb1, hc00, hc01, hc11, evalMod]
    push_cast; field_simp [hdiff]; ring
  have hab0 : blindAb0 ℓ μ₁ μ₂ r₀ r₁ = ((invA u v * (invB u v).a : ℤ) : ZMod r) := by
    simp only [blindAb0, hab1, hc00, hc01, evalMod]
    push_cast; ring
  exact ⟨by simp [blindA2, hc01], hab0, hab1⟩

/-- **Sign-Free `O(1)` Secret Recovery for CM 2D**:
From the CRT-lifted 3 integers `(A2, Ab0, Ab1) = (invA², invA * invB.a, invA * invB.b)`,
recover the secret discrete logarithm `x : ZMod ℓ` in `O(1)` operations with zero search and
zero square roots! -/
theorem cm2D_blind_O1_recovery {t n : ℤ} {ℓ : ℕ} [Fact ℓ.Prime]
    (lam : ZMod ℓ) (hlam : lam ^ 2 - (t : ZMod ℓ) * lam + (n : ZMod ℓ) = 0)
    (u v : QuadOrder t n) (x : ZMod ℓ)
    (h1 : evalMod lam u + x * evalMod lam v = 0)
    (h2 : -x * evalMod lam (conj u) + evalMod lam (conj v) = 0)
    (hA_ne : (invA u v : ZMod ℓ) ≠ 0)
    (hB_ne : 2 * evalMod lam (conj (invB u v)) ≠ 0) :
    let Ab_conj : QuadOrder t n := ⟨invA u v * (invB u v).a + t * (invA u v * (invB u v).b),
                                    -(invA u v * (invB u v).b)⟩
    2 * evalMod lam Ab_conj ≠ 0 ∧
    x = -((invA u v ^ 2 : ℤ) : ZMod ℓ) * (2 * evalMod lam Ab_conj)⁻¹ := by
  intro Ab_conj
  have hAb_eq : evalMod lam Ab_conj = (invA u v : ZMod ℓ) * evalMod lam (conj (invB u v)) := by
    simp only [Ab_conj, evalMod, conj]
    push_cast; ring
  have hden_ne : 2 * evalMod lam Ab_conj ≠ 0 := by
    rw [hAb_eq]
    have : 2 * ((invA u v : ZMod ℓ) * evalMod lam (conj (invB u v))) =
        (invA u v : ZMod ℓ) * (2 * evalMod lam (conj (invB u v))) := by ring
    rw [this]
    exact mul_ne_zero hA_ne hB_ne
  refine ⟨hden_ne, ?_⟩
  have hnu := evalMod_norm lam hlam u
  have hnv := evalMod_norm lam hlam v
  have hconj_invB : evalMod lam (conj (invB u v)) = evalMod lam (conj u) * evalMod lam v := by
    have hcmul : conj (invB u v) = mul (conj u) v := by
      ext <;> simp [invB, conj, mul] <;> ring
    rw [hcmul, evalMod_mul lam hlam (conj u) v]
  have hlin : (invA u v : ZMod ℓ) + 2 * x * evalMod lam (conj (invB u v)) = 0 := by
    rw [hconj_invB]
    have hAcast : (invA u v : ZMod ℓ) = (norm u : ZMod ℓ) - (norm v : ZMod ℓ) := by
      simp [invA]
    rw [hAcast, hnu, hnv]
    linear_combination evalMod lam (conj u) * h1 - evalMod lam v * h2
  rw [eq_mul_inv_iff_mul_eq₀ hden_ne, hAb_eq]
  push_cast
  linear_combination (invA u v : ZMod ℓ) * hlin

end BlindRecoveryV2.CM2DRecovery

end
