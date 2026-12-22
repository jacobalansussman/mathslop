module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Basis-Free ATG Cross-Cut 4-Tensor Attack on Singular / Over-Oiled UOV (`UOVCrossCutAttack`)

Proves: (1) `uov_crossCut_gl_equivariant` (`GL_n` equivariance of `C = ∑ a, F_a ⊗ F_a`),
(2) `uov_every_form_singular_when_o_gt_v` (every `F_a` is singular when `2 dim(O) > n`), and
(3) `uov_crossCut_oil_tensor_kernel_lb` (`o² - (n - o)² ≤ finrank K (ker C.mulVecLin)`).
-/

namespace PQCATG.UOVCrossCutAttack

open scoped BigOperators Matrix
open Module

/-- Explicit Kronecker product `(A ⊗ B)[(i,k),(j,l)] = A i j * B k l`. -/
def kron {K : Type*} [CommRing K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) : Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

/-- The basis-free ATG cross-cut 4-tensor matrix `C[(i,k),(j,l)] = ∑ a, F_a[i,j] * F_a[k,l]`. -/
def crossCutMat {K : Type*} [CommRing K] {m n : ℕ}
    (F : Fin m → Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  Matrix.of fun p q => ∑ a : Fin m, F a p.1 q.1 * F a p.2 q.2

private lemma kron_mul_kron {K : Type*} [CommRing K] {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) K) :
    kron A B * kron C D = kron (A * C) (B * D) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.mul_apply, kron, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- **Basis-Free `GL_n` Equivariance of the ATG Cross-Cut 4-Tensor:**
Under ANY secret linear change of variables `F_a ↦ Tᵀ * F_a * T`,
`crossCutMat (fun a => Tᵀ * F a * T) = kron Tᵀ Tᵀ * crossCutMat F * kron T T`. -/
theorem uov_crossCut_gl_equivariant {K : Type*} [CommRing K] {m n : ℕ}
    (F : Fin m → Matrix (Fin n) (Fin n) K) (T : Matrix (Fin n) (Fin n) K) :
    crossCutMat (fun a => Tᵀ * F a * T) = kron Tᵀ Tᵀ * crossCutMat F * kron T T := by
  have hsum : crossCutMat F = ∑ a : Fin m, kron (F a) (F a) := by
    ext ⟨i, k⟩ ⟨j, l⟩; simp [crossCutMat, kron]
  have hsum2 : crossCutMat (fun a => Tᵀ * F a * T) =
      ∑ a : Fin m, kron (Tᵀ * F a * T) (Tᵀ * F a * T) := by
    ext ⟨i, k⟩ ⟨j, l⟩; simp [crossCutMat, kron]
  rw [hsum, hsum2, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [kron_mul_kron, kron_mul_kron]

section FieldRankTheorems

variable {K : Type*} [Field K] {m n : ℕ}

/-- Orthogonal complement `O⊥ = {w : Fin n → K | ∀ u ∈ O, dotProduct u w = 0}` as a submodule. -/
def dotPerp (O : Submodule K (Fin n → K)) : Submodule K (Fin n → K) where
  carrier := {w | ∀ u ∈ O, dotProduct u w = 0}
  add_mem' hw₁ hw₂ u hu := by rw [dotProduct_add, hw₁ u hu, hw₂ u hu, add_zero]
  zero_mem' u _ := by simp [dotProduct]
  smul_mem' c w hw u hu := by rw [dotProduct_smul, hw u hu, smul_zero]

/-- Dimension of `dotPerp O`: `finrank K (dotPerp O) + finrank K O = n`. -/
lemma finrank_dotPerp_add (O : Submodule K (Fin n → K)) :
    finrank K (dotPerp O) + finrank K O = n := by
  let evalMap : (Fin n → K) →ₗ[K] Module.Dual K O :=
    { toFun := fun w =>
        { toFun := fun u => dotProduct u.1 w
          map_add' := fun u₁ u₂ => add_dotProduct u₁.1 u₂.1 w
          map_smul' := fun c u => by simp [smul_dotProduct] }
      map_add' := fun w₁ w₂ => by ext u; exact dotProduct_add u.1 w₁ w₂
      map_smul' := fun c w => by ext u; simp [dotProduct_smul] }
  have hker : LinearMap.ker evalMap = dotPerp O := by
    ext w; simp [evalMap, dotPerp, LinearMap.ext_iff]
  have hsurj : Function.Surjective evalMap := by
    intro φ
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (p := O) φ
    refine ⟨fun j => ψ (Pi.single j 1), ?_⟩
    ext ⟨u, hu⟩
    change dotProduct u (fun j => ψ (Pi.single j 1)) = φ ⟨u, hu⟩
    have hsum : u = ∑ j : Fin n, u j • Pi.single j (1 : K) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    calc dotProduct u (fun j => ψ (Pi.single j 1))
        = ∑ j : Fin n, u j * ψ (Pi.single j 1) := rfl
      _ = ψ (∑ j : Fin n, u j • Pi.single j (1 : K)) := by rw [map_sum]; simp [smul_eq_mul]
      _ = ψ u := by rw [← hsum]
      _ = φ ⟨u, hu⟩ := by simpa using LinearMap.congr_fun hψ ⟨u, hu⟩
  have hrg : LinearMap.range evalMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn : finrank K (LinearMap.range evalMap) + finrank K (LinearMap.ker evalMap) =
      finrank K (Fin n → K) := by
    rw [← LinearEquiv.finrank_eq evalMap.quotKerEquivRange, Submodule.finrank_quotient_add_finrank]
  rw [hker, hrg, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hrn
  omega

/-- **Singularity of Every Public Form When `o > v` (Naive Kipnis–Shamir `F₁⁻¹ F₂` Fails!):**
If `O ⊆ Kⁿ` is totally isotropic for `F_a` and `n < 2 * finrank K O`, then `F_a` has a nonzero
kernel vector inside `O`! -/
theorem uov_every_form_singular_when_o_gt_v
    (O : Submodule K (Fin n → K)) (F_a : Matrix (Fin n) (Fin n) K)
    (hiso : ∀ u ∈ O, ∀ v ∈ O, dotProduct u (F_a.mulVec v) = 0)
    (hgt : n < 2 * finrank K O) :
    ∃ v ∈ O, v ≠ 0 ∧ F_a.mulVec v = 0 := by
  let f : O →ₗ[K] dotPerp O :=
    { toFun := fun v => ⟨F_a.mulVec v.1, fun u hu => hiso u hu v.1 v.2⟩
      map_add' := fun v₁ v₂ => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c v => by ext i; simp [Matrix.mulVec_smul] }
  have hperp := finrank_dotPerp_add O
  have hrg_le : finrank K (LinearMap.range f) ≤ finrank K (dotPerp O) := Submodule.finrank_le _
  have hrn : finrank K (LinearMap.range f) + finrank K (LinearMap.ker f) = finrank K O := by
    rw [← LinearEquiv.finrank_eq f.quotKerEquivRange, Submodule.finrank_quotient_add_finrank]
  have hker_pos : 0 < finrank K (LinearMap.ker f) := by omega
  have hnt : Nontrivial (LinearMap.ker f) := Module.finrank_pos_iff.mp hker_pos
  obtain ⟨⟨⟨v, hvO⟩, hv_ker⟩, hv_ne⟩ := exists_ne (0 : LinearMap.ker f)
  refine ⟨v, hvO, fun h0 => hv_ne (Subtype.ext (Subtype.ext h0)), ?_⟩
  exact congrArg Subtype.val (LinearMap.mem_ker.mp hv_ker)

/-- Subspace `O ⊗ O` inside `Fin n × Fin n → K` (tensors whose rows and columns lie in `O`). -/
def tensorSq (O : Submodule K (Fin n → K)) : Submodule K (Fin n × Fin n → K) where
  carrier := {X | (∀ i, (fun j => X (i, j)) ∈ O) ∧ (∀ j, (fun i => X (i, j)) ∈ O)}
  add_mem' hX hY := ⟨fun i => O.add_mem (hX.1 i) (hY.1 i), fun j => O.add_mem (hX.2 j) (hY.2 j)⟩
  zero_mem' := ⟨fun _ => O.zero_mem, fun _ => O.zero_mem⟩
  smul_mem' c _ hX := ⟨fun i => O.smul_mem c (hX.1 i), fun j => O.smul_mem c (hX.2 j)⟩

/-- Exact dimension `finrank K (tensorSq O) = (finrank K O)²`. -/
lemma finrank_tensorSq (O : Submodule K (Fin n → K)) :
    finrank K (tensorSq O) = (finrank K O) ^ 2 := by
  let b := Module.finBasis K O
  let o := finrank K O
  let φ : (Fin o × Fin o → K) →ₗ[K] tensorSq O :=
    { toFun := fun C =>
        ⟨fun p => ∑ r : Fin o, ∑ s : Fin o, C (r, s) * (b r).1 p.1 * (b s).1 p.2,
         ⟨fun i => by
            have heq : (fun j => ∑ r : Fin o, ∑ s : Fin o, C (r, s) * (b r).1 i * (b s).1 j) =
                ∑ r : Fin o, ∑ s : Fin o, (C (r, s) * (b r).1 i) • (b s).1 := by
              ext j; simp [Finset.sum_apply, smul_eq_mul, mul_assoc]
            rw [heq]; exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
              O.smul_mem _ (b _).2,
          fun j => by
            have heq : (fun i => ∑ r : Fin o, ∑ s : Fin o, C (r, s) * (b r).1 i * (b s).1 j) =
                ∑ r : Fin o, ∑ s : Fin o, (C (r, s) * (b s).1 j) • (b r).1 := by
              ext i; simp [Finset.sum_apply, smul_eq_mul]; refine Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
            rw [heq]; exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
              O.smul_mem _ (b _).2⟩⟩
      map_add' := fun C₁ C₂ => by
        ext ⟨i, j⟩; simp only [Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      map_smul' := fun c C => by
        ext ⟨i, j⟩; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }
  have hbij : Function.Bijective φ := by
    constructor
    · intro C₁ C₂ hEq
      have hval : ∀ i j, ∑ r : Fin o, ∑ s : Fin o, (C₁ (r, s) - C₂ (r, s)) * (b r).1 i * (b s).1 j = 0 := by
        intro i j
        have h := congrFun (congrArg Subtype.val hEq) (i, j)
        dsimp [φ] at h
        have hsub : ∑ r : Fin o, ∑ s : Fin o, (C₁ (r, s) - C₂ (r, s)) * (b r).1 i * (b s).1 j =
            (∑ r : Fin o, ∑ s : Fin o, C₁ (r, s) * (b r).1 i * (b s).1 j) -
            (∑ r : Fin o, ∑ s : Fin o, C₂ (r, s) * (b r).1 i * (b s).1 j) := by
          simp only [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [hsub, h, sub_self]
      have hlin := b.linearIndependent
      ext ⟨r, s⟩
      have hs0 : ∀ i : Fin n, ∑ r' : Fin o, (C₁ (r', s) - C₂ (r', s)) * (b r').1 i = 0 := by
        intro i
        have hcomb : (∑ s' : Fin o, (∑ r' : Fin o, (C₁ (r', s') - C₂ (r', s')) * (b r').1 i) • b s') = 0 := by
          apply Subtype.ext; ext j
          simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact hval i j
        exact Fintype.linearIndependent_iff.mp hlin _ hcomb s
      have hr0 : (∑ r' : Fin o, (C₁ (r', s) - C₂ (r', s)) • b r') = 0 := by
        apply Subtype.ext; ext i
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
        exact hs0 i
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin _ hr0 r)
    · intro ⟨X, hX1, hX2⟩
      let rowCoord : Fin n → Fin o → K := fun i s => b.repr ⟨fun j => X (i, j), hX1 i⟩ s
      have hrow : ∀ i j, X (i, j) = ∑ s : Fin o, rowCoord i s * (b s).1 j := fun i j => by
        have h := congrFun (congrArg Subtype.val (b.sum_repr ⟨fun j => X (i, j), hX1 i⟩)) j
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at h
        exact h.symm
      choose ψ hψ using fun s : Fin o => LinearMap.exists_extend (p := O) (b.coord s)
      have hcol_in_O : ∀ s : Fin o, (fun i => rowCoord i s) ∈ O := fun s => by
        have heq : (fun i => rowCoord i s) = ∑ j : Fin n, (ψ s (Pi.single j 1)) • (fun i => X (i, j)) := by
          ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hsum : (fun j => X (i, j)) = ∑ j : Fin n, X (i, j) • Pi.single j (1 : K) := by
            ext k; simp [Finset.sum_apply, Pi.single_apply]
          calc rowCoord i s = (b.coord s) ⟨fun j => X (i, j), hX1 i⟩ := rfl
            _ = ψ s (fun j => X (i, j)) := (LinearMap.congr_fun (hψ s) ⟨fun j => X (i, j), hX1 i⟩).symm
            _ = ψ s (∑ j : Fin n, X (i, j) • Pi.single j (1 : K)) := by rw [← hsum]
            _ = ∑ j : Fin n, ψ s (Pi.single j 1) * X (i, j) := by
                rw [map_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [map_smul]; simp [mul_comm]
        rw [heq]; exact Submodule.sum_mem _ fun j _ => O.smul_mem _ (hX2 j)
      refine ⟨fun p => b.repr ⟨fun i => rowCoord i p.2, hcol_in_O p.2⟩ p.1, ?_⟩
      apply Subtype.ext; ext ⟨i, j⟩; dsimp [φ]
      rw [hrow i j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hr := congrFun (congrArg Subtype.val (b.sum_repr ⟨fun i => rowCoord i s, hcol_in_O s⟩)) i
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr
      rw [← Finset.sum_mul, hr]
  rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ hbij),
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, sq]

/-- **One-Shot Singular-UOV ATG Cross-Cut Kernel Lower Bound (`o² - (n - o)² ≤ dim ker(C)`):**
For ANY isotropic quadratic pencil `F` vanishing on an `o`-dimensional Oil subspace `O ⊆ Kⁿ`,
`C = ∑ a, F_a ⊗ F_a` maps `O ⊗ O` into `O⊥ ⊗ O⊥`, forcing `o² - (n - o)² ≤ dim ker(C)`! -/
theorem uov_crossCut_oil_tensor_kernel_lb
    (O : Submodule K (Fin n → K))
    (F : Fin m → Matrix (Fin n) (Fin n) K)
    (hiso : ∀ a : Fin m, ∀ u ∈ O, ∀ v ∈ O, dotProduct u ((F a).mulVec v) = 0) :
    (finrank K O) ^ 2 - (n - finrank K O) ^ 2 ≤
      finrank K (LinearMap.ker (crossCutMat F).mulVecLin) := by
  let C := crossCutMat F
  have hmaps : ∀ X ∈ tensorSq O, C.mulVec X ∈ tensorSq (dotPerp O) := by
    intro X hX
    have hmul : ∀ i k, C.mulVec X (i, k) =
        ∑ a : Fin m, ∑ j : Fin n, ∑ l : Fin n, F a i j * F a k l * X (j, l) := by
      intro i k
      simp only [C, crossCutMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
      calc ∑ j : Fin n, ∑ l : Fin n, (∑ a : Fin m, F a i j * F a k l) * X (j, l)
          = ∑ j : Fin n, ∑ l : Fin n, ∑ a : Fin m, F a i j * F a k l * X (j, l) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
        _ = ∑ j : Fin n, ∑ a : Fin m, ∑ l : Fin n, F a i j * F a k l * X (j, l) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Fin m, ∑ j : Fin n, ∑ l : Fin n, F a i j * F a k l * X (j, l) := Finset.sum_comm
    constructor
    · intro i u hu
      change ∑ k : Fin n, u k * C.mulVec X (i, k) = 0
      simp_rw [hmul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hterm : ∑ k : Fin n, ∑ l : Fin n, u k * (F a i j * F a k l * X (j, l)) =
          F a i j * dotProduct u ((F a).mulVec (fun l => X (j, l))) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hterm, hiso a u hu _ (hX.1 j), mul_zero]
    · intro k u hu
      change ∑ i : Fin n, u i * C.mulVec X (i, k) = 0
      simp_rw [hmul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hcomm : ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, u i * (F a i j * F a k l * X (j, l)) =
          ∑ l : Fin n, F a k l * dotProduct u ((F a).mulVec (fun j => X (j, l))) := by
        calc ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, u i * (F a i j * F a k l * X (j, l))
            = ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n, u i * (F a i j * F a k l * X (j, l)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, u i * (F a i j * F a k l * X (j, l)) :=
              Finset.sum_comm
          _ = ∑ l : Fin n, F a k l * dotProduct u ((F a).mulVec (fun j => X (j, l))) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hcomm]; exact Finset.sum_eq_zero fun l _ => by rw [hiso a u hu _ (hX.2 l), mul_zero]
  let g : tensorSq O →ₗ[K] tensorSq (dotPerp O) :=
    { toFun := fun X => ⟨C.mulVec X.1, hmaps X.1 X.2⟩
      map_add' := fun X Y => by ext p; simp [Matrix.mulVec_add]
      map_smul' := fun c X => by ext p; simp [Matrix.mulVec_smul] }
  let emb : LinearMap.ker g →ₗ[K] LinearMap.ker C.mulVecLin :=
    LinearMap.codRestrict (LinearMap.ker C.mulVecLin)
      ((tensorSq O).subtype.comp (LinearMap.ker g).subtype) fun X => by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        exact congrArg Subtype.val (LinearMap.mem_ker.mp X.2)
  have hinj : Function.Injective emb := by
    intro X Y h
    have h1 : (emb X).1 = (emb Y).1 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h1)
  have hker_le : finrank K (LinearMap.ker g) ≤ finrank K (LinearMap.ker C.mulVecLin) := by
    rw [← LinearMap.finrank_range_of_inj hinj]; exact Submodule.finrank_le _
  have hrn : finrank K (LinearMap.range g) + finrank K (LinearMap.ker g) = finrank K (tensorSq O) := by
    rw [← LinearEquiv.finrank_eq g.quotKerEquivRange, Submodule.finrank_quotient_add_finrank]
  have hrg_le : finrank K (LinearMap.range g) ≤ finrank K (tensorSq (dotPerp O)) := Submodule.finrank_le _
  have hperp := finrank_dotPerp_add O
  have hperp_eq : finrank K (dotPerp O) = n - finrank K O := by omega
  rw [finrank_tensorSq O] at hrn
  rw [finrank_tensorSq (dotPerp O), hperp_eq] at hrg_le
  change (finrank K O) ^ 2 - (n - finrank K O) ^ 2 ≤ finrank K (LinearMap.ker C.mulVecLin)
  omega

end FieldRankTheorems

end PQCATG.UOVCrossCutAttack

end