import BroadActualLoss
import StrongStep

namespace NewBounds

noncomputable def strong_xGrid (k : ℕ) : ℝ := (strong_computedTrace.grid[k]!:ℝ)/U

theorem strong_xGrid_step {n : ℕ} (hn : n<311) : strong_xGrid n < strong_xGrid (n+1) := by
  unfold strong_xGrid
  exact div_lt_div_of_pos_right (by exact_mod_cast (strong_trace_grid hn).1) (by norm_num [U])

theorem strong_xGrid_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 311) : strong_xGrid i ≤ strong_xGrid j := by
  induction j with
  | zero =>
    have he : i=0 := by omega
    simp [he]
  | succ j ih =>
    by_cases h : i=j+1
    · simp [h]
    · exact (ih (by omega) (by omega)).trans (strong_xGrid_step (by omega)).le

theorem strong_xGrid_start : strong_xGrid 0 = (6332/125:ℝ) := by
  have h : strong_computedTrace.grid[0]! = 50656 := by native_decide
  norm_num [strong_xGrid,h,U]

theorem strong_xGrid_min {n : ℕ} (hn : n≤311) : (6332/125:ℝ)≤strong_xGrid n :=
  strong_xGrid_start ▸ strong_xGrid_mono (Nat.zero_le _) hn

theorem strong_grid_causal_real {n : ℕ} (hn : n<311) :
    strong_xGrid (n+1)/2-2 < strong_xGrid n := by
  have h := (strong_trace_grid hn).2
  have hmin := strong_xGrid_min (n := n+1) (by omega)
  have ha : 4000 ≤ strong_computedTrace.grid[n+1]! := by
    unfold strong_xGrid at hmin
    have hh : (4000:ℝ)≤(strong_computedTrace.grid[n+1]!:ℝ) := by norm_num [U] at hmin; linarith
    exact_mod_cast hh
  have hh : (strong_computedTrace.grid[n+1]!:ℝ)-4000 < 2*(strong_computedTrace.grid[n]!:ℝ) := by
    have hc : ((strong_computedTrace.grid[n+1]!-4000:ℕ):ℝ) < ((2*strong_computedTrace.grid[n]!:ℕ):ℝ) := by
      exact_mod_cast h
    simpa only [Nat.cast_sub ha,Nat.cast_mul,Nat.cast_ofNat] using hc
  unfold strong_xGrid
  change (strong_computedTrace.grid[n+1]!:ℝ)/1000/2-2 < (strong_computedTrace.grid[n]!:ℝ)/1000
  linarith only [hh]

noncomputable def strong_primeMode (N j : ℕ) : Finset ℕ := by
  classical
  exact N.primeFactors.filter (fun r => r%j=1)

noncomputable def strong_actualMass (N j k : ℕ) : ℝ :=
  if k=0 then 0 else OPN.binMass (strong_primeMode N j) (Real.exp (strong_xGrid k))

theorem strong_actualMass_bin {N j k : ℕ} (hk : k<311)
    (hmin : ∀ r ∈ N.primeFactors, (6332/125:ℝ) ≤ Real.log (r:ℝ)) :
    strong_actualMass N j (k+1)-strong_actualMass N j k =
      ∑ r ∈ (strong_primeMode N j).filter (fun r : ℕ => (k=0 ∨ strong_xGrid k < Real.log (r:ℝ)) ∧
        Real.log (r:ℝ) ≤ strong_xGrid (k+1)), (r:ℝ)⁻¹ := by
  classical
  unfold strong_actualMass
  rw [if_neg (by omega)]
  by_cases h : k=0
  · subst k
    simp only [if_true,sub_zero,true_or,true_and]
    unfold OPN.binMass
    congr 1
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr,hh⟩
      have hr0 : 0 < (r:ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
      exact ⟨hr,by simpa [Real.log_exp] using Real.log_le_log hr0 hh⟩
    · rintro ⟨hr,hh⟩
      have hr0 : 0 < (r:ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
      exact ⟨hr,(Real.exp_log hr0) ▸ Real.exp_le_exp.mpr hh⟩
  · rw [if_neg h,OPN.binMass_diff _ (Real.exp_le_exp.mpr (strong_xGrid_step hk).le)]
    congr 1
    ext r
    simp only [Finset.mem_filter,h,false_or]
    constructor
    · rintro ⟨hr,hL,hR⟩
      have hr0 : 0 < (r:ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
      refine ⟨hr,?_,?_⟩
      · rw [← Real.log_exp (strong_xGrid k),Real.log_lt_log_iff (Real.exp_pos _) hr0]
        exact hL
      · simpa [Real.log_exp] using Real.log_le_log hr0 hR
    · rintro ⟨hr,hL,hR⟩
      have hr0 : 0 < (r:ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
      exact ⟨hr,(Real.exp_log hr0) ▸ Real.exp_lt_exp.mpr hL,
        (Real.exp_log hr0) ▸ Real.exp_le_exp.mpr hR⟩

theorem strong_assigned_bin {y : ℝ} {n : ℕ} (hn : n≤311)
    (hy : (6332/125:ℝ)≤y) (hyn : y<strong_xGrid n) :
    ∃ k < n, (k=0 ∨ strong_xGrid k<y) ∧ y≤strong_xGrid (k+1) := by
  induction n with
  | zero => rw [strong_xGrid_start] at hyn; linarith
  | succ n ih =>
    by_cases h : strong_xGrid n<y
    · exact ⟨n,by omega,Or.inr h,hyn.le⟩
    · by_cases h2 : y=strong_xGrid n
      · cases n with
        | zero => exact ⟨0,by omega,Or.inl rfl,hyn.le⟩
        | succ n =>
          have hh : strong_xGrid n<y := by rw [h2]; exact strong_xGrid_step (by omega)
          exact ⟨n,by omega,Or.inr hh,h2.le⟩
      · have hh : y<strong_xGrid n := lt_of_le_of_ne (le_of_not_gt h) h2
        obtain ⟨k,hk,hL,hR⟩ := ih (by omega) hh
        exact ⟨k,by omega,hL,hR⟩

#print axioms strong_actualMass_bin
#print axioms strong_assigned_bin
end NewBounds

namespace NewBounds

theorem strong_grid_weight_eq {j n k : ℕ} (hj : j=3∨j=5) (hn : n<311) (hk : k<n)
    (hcover : strong_xGrid k ≤ strong_xGrid (n+1)/2-2) :
    strong_signedWeight j n k = OPNTable.broadDenLoss (OPNTable.shift j)
      (strong_xGrid (n+1)/2-2) (Real.exp (strong_xGrid k)) := by
  let a := strong_computedTrace.grid[k]!
  let z := strong_computedTrace.grid[n+1]!
  have ha : (6332/125:ℝ)≤strong_xGrid k := strong_xGrid_min (by omega)
  have hz : (6332/125:ℝ)≤strong_xGrid (n+1) := strong_xGrid_min (by omega)
  have hc' : (a:ℝ)*2 ≤ (z:ℝ)-4000 := by
    change (a:ℝ)/1000 ≤ (z:ℝ)/1000/2-2 at hcover
    linarith only [hcover]
  have hz₀ : 4000≤z := by
    have hh : (4000:ℝ)≤z := by change (6332/125:ℝ) ≤ (z:ℝ)/1000 at hz; linarith
    exact_mod_cast hh
  have hcov : 2*a≤z-4*U := by
    change 2*a≤z-4000
    have hh : ((2*a:ℕ):ℝ) ≤ ((z-4000:ℕ):ℝ) := by
      rw [Nat.cast_sub hz₀,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
      linarith only [hc']
    exact_mod_cast hh
  have hcov' : strong_covered strong_computedTrace n k = true := decide_eq_true hcov
  have hsub : 2*a≤strong_den strong_computedTrace j n := hcov.trans (Nat.le_add_right _ _)
  have hden : (strong_den strong_computedTrace j n:ℝ) = (z:ℝ)-4000+2*(b j:ℝ) := by
    unfold strong_den
    change ((z-4000+2*b j:ℕ):ℝ) = _
    push_cast [Nat.cast_sub hz₀]
    rfl
  have hnum : (strong_numer strong_computedTrace j n k:ℝ) =
      (strong_den strong_computedTrace j n:ℝ)-2*(a:ℝ)+8000 := by
    unfold strong_numer
    change ((strong_den strong_computedTrace j n-2*a+8000:ℕ):ℝ) = _
    rw [Nat.cast_add,Nat.cast_sub hsub,Nat.cast_mul]
    norm_num
  have hs : OPNTable.shift j = (b j:ℝ)/1000 := by
    rcases hj with rfl | rfl <;> norm_num [OPNTable.shift,b]
  unfold strong_signedWeight strong_effectiveWeight strong_rawWeight OPNTable.broadDenLoss
  rw [if_pos hk,if_pos hcov',Real.log_exp,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,hnum,hden,hs]
  change _ = (((z:ℝ)/1000/2-2-(a:ℝ)/1000+(b j:ℝ)/1000+4)/
    ((z:ℝ)/1000/2-2+(b j:ℝ)/1000))*
      (1+199*(((z:ℝ)/1000/2-2-(a:ℝ)/1000+(b j:ℝ)/1000+4)/
        ((z:ℝ)/1000/2-2+(b j:ℝ)/1000)))/200
  have hdenpos : 0 < (z:ℝ)/1000/2-2+(b j:ℝ)/1000 := by
    have hc : (0:ℝ)≤b j := Nat.cast_nonneg _
    change (6332/125:ℝ) ≤ (z:ℝ)/1000 at hz
    linarith only [hz,hc]
  have hdenpos' : 0 < (z:ℝ)-4000+2*(b j:ℝ) := by linarith only [hdenpos]
  have hratio : ((z:ℝ)/1000/2-2-(a:ℝ)/1000+(b j:ℝ)/1000+4)/
    ((z:ℝ)/1000/2-2+(b j:ℝ)/1000) =
    ((z:ℝ)-4000+2*(b j:ℝ)-2*(a:ℝ)+8000)/((z:ℝ)-4000+2*(b j:ℝ)) := by
    apply (div_eq_div_iff hdenpos.ne' hdenpos'.ne').mpr
    ring
  rw [hratio]
  field_simp [hdenpos'.ne']
  <;> ring

#print axioms strong_grid_weight_eq
end NewBounds

namespace NewBounds

theorem strong_bin_weight_majorant {j n k : ℕ} (hj : j=3∨j=5) (hn : n<311) (hk : k<n)
    {v y : ℝ} (hv : Real.log (OPNTable.X:ℝ)≤v) (hV : v≤strong_xGrid (n+1)/2-2)
    (hyv : y≤v) (hy : (6332/125:ℝ)≤y) (hkay : strong_xGrid k≤y) :
    OPNTable.broadDenLoss (OPNTable.shift j) v (Real.exp y) ≤ strong_signedWeight j n k := by
  let V := strong_xGrid (n+1)/2-2
  let b := OPNTable.shift j
  have hb : 0<b := by rcases hj with rfl | rfl <;> norm_num [b,OPNTable.shift]
  have hv0 : 0<v+b := by linarith only [hv,OPNTable.log_cutoffs.1,hb]
  have hV0 : 0<V+b := by
    change v≤V at hV
    linarith only [hv0,hV]
  have hy0 : 0≤(v-y+b+4)/(v+b) := by
    exact div_nonneg (by linarith only [hyv,hb]) hv0.le
  rw [strong_grid_weight_eq hj hn hk (hkay.trans (hyv.trans hV))]
  unfold OPNTable.broadDenLoss
  rw [Real.log_exp,Real.log_exp]
  apply OPN.weightPol_mono hy0
  apply (OPN.weight_arg_mono hV hv0 (by linarith only [hy])).trans
  exact div_le_div_of_nonneg_right (by linarith only [hkay]) hV0.le

theorem strong_prime_loss_binned {N j n : ℕ} (hj : j=3∨j=5) (hn : n<311)
    {v : ℝ} (hv : Real.log (OPNTable.X:ℝ)≤v) (hV : v≤strong_xGrid (n+1)/2-2)
    (hmin : ∀ r ∈ N.primeFactors, (6332/125:ℝ)≤Real.log (r:ℝ)) :
    (∑ r ∈ N.primeFactors.filter (fun r => r≤⌊Real.exp v⌋₊ ∧ r%j=1),
      (r:ℝ)⁻¹ * OPNTable.broadDenLoss (OPNTable.shift j) v r) ≤
        ∑ k ∈ Finset.range n, strong_signedWeight j n k*(strong_actualMass N j (k+1)-strong_actualMass N j k) := by
  classical
  let s := strong_primeMode N j
  let B := fun k : ℕ => s.filter (fun r : ℕ => (k=0∨strong_xGrid k<Real.log (r:ℝ)) ∧
    Real.log (r:ℝ)≤strong_xGrid (k+1))
  let V := strong_xGrid (n+1)/2-2
  let R := s.filter (fun r => r≤⌊Real.exp v⌋₊)
  have he : N.primeFactors.filter (fun r => r≤⌊Real.exp v⌋₊ ∧ r%j=1) = R := by
    ext r
    simp only [R,s,strong_primeMode,Finset.mem_filter]
    tauto
  rw [he]
  have hvn : v<strong_xGrid n := hV.trans_lt (strong_grid_causal_real hn)
  have hh (r : ℕ) (hr : r∈R) : Real.log (r:ℝ)≤v := by
    have hR := Finset.mem_filter.mp hr
    have hp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hR.1).1
    have h := Real.log_le_log (show (0:ℝ)<r by exact_mod_cast hp.pos)
      ((Nat.le_floor_iff (Real.exp_pos v).le).mp hR.2)
    rwa [Real.log_exp] at h
  have hcover : R ⊆ (Finset.range n).biUnion B := by
    intro r hr
    have hr' := (Finset.mem_filter.mp hr).1
    obtain ⟨k,hk,hL,hR⟩ := strong_assigned_bin (by omega)
      (hmin r (Finset.mem_filter.mp hr').1) ((hh r hr).trans_lt hvn)
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr hk,Finset.mem_filter.mpr ⟨hr',hL,hR⟩⟩
  let F := fun r : ℕ => if r∈R then
    (r:ℝ)⁻¹*OPNTable.broadDenLoss (OPNTable.shift j) v r else 0
  have hF (r : ℕ) : 0≤F r := by
    unfold F
    split_ifs with hr
    · have hpos : 0<OPNTable.shift j := by rcases hj with rfl|rfl <;> norm_num [OPNTable.shift]
      have hV : 0<v+OPNTable.shift j := by linarith only [hv,OPNTable.log_cutoffs.1,hpos]
      exact mul_nonneg (by positivity) (OPN.weightPol_nonneg (div_nonneg (by linarith only [hh r hr,hpos]) hV.le))
    · exact le_rfl
  calc
    _ = ∑ r ∈ R, F r := by apply Finset.sum_congr rfl; intro _ hr; simp [F,hr]
    _ ≤ ∑ r ∈ (Finset.range n).biUnion B, F r := Finset.sum_le_sum_of_subset_of_nonneg hcover (fun r _ _ => hF r)
    _ ≤ ∑ k ∈ Finset.range n, ∑ r ∈ B k, F r := by
      apply le_of_eq
      apply Finset.sum_biUnion
      intro k hk l hl hkl
      change Disjoint (B k) (B l)
      rw [Finset.disjoint_left]
      intro r hkr hlr
      have hkn := Finset.mem_range.mp hk
      have hln := Finset.mem_range.mp hl
      have hk' := (Finset.mem_filter.mp hkr).2
      have hl' := (Finset.mem_filter.mp hlr).2
      rcases lt_or_gt_of_ne hkl with ht|ht
      · have hmono := strong_xGrid_mono (show k+1≤l by omega) (show l≤311 by omega)
        have hlt := hl'.1.resolve_left (by omega)
        exact not_lt_of_ge (hk'.2.trans hmono) hlt
      · have hmono := strong_xGrid_mono (show l+1≤k by omega) (show k≤311 by omega)
        have hlt := hk'.1.resolve_left (by omega)
        exact not_lt_of_ge (hl'.2.trans hmono) hlt
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn := Finset.mem_range.mp hk
      rw [strong_actualMass_bin (by omega) hmin,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r hr
      have hnon : 0≤strong_signedWeight j n k := by unfold strong_signedWeight; positivity
      unfold F
      split_ifs with hR
      · have hr' := (Finset.mem_filter.mp hr).1
        have hlog := hmin r (Finset.mem_filter.mp hr').1
        have hkay : strong_xGrid k ≤ Real.log (r:ℝ) := by
          rcases (Finset.mem_filter.mp hr).2.1 with h|h
          · rwa [h,strong_xGrid_start]
          · exact h.le
        have hmaj := strong_bin_weight_majorant hj hn hkn hv hV (hh r hR) hlog hkay
        have hp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr').1
        rw [Real.exp_log (by exact_mod_cast hp.pos : (0:ℝ)<r)] at hmaj
        simpa [mul_comm] using mul_le_mul_of_nonneg_right hmaj (show (0:ℝ)≤(r:ℝ)⁻¹ by positivity)
      · exact mul_nonneg hnon (by positivity)

#print axioms strong_prime_loss_binned
end NewBounds

namespace NewBounds

theorem strong_denominator_retains_certificate (hRR : OPNTable.RRBounds) {N j n : ℕ}
    (hj : j=3∨j=5) (hn : n<311) {v : ℝ} (hv : Real.log (OPNTable.X:ℝ)≤v)
    (hV : v≤strong_xGrid (n+1)/2-2)
    (hmin : ∀ r ∈ N.primeFactors, (6332/125:ℝ)≤Real.log (r:ℝ))
    (hbound : ∀ k ≤ n, strong_actualMass N j k≤strong_signedMass j k) :
    (1-(strong_stepLoss strong_computedTrace j n:ℝ)/D) *
      OPN.sieveSum (OPNTable.localWeight j) ⌊Real.exp v⌋₊ ≤
        OPN.sieveSum (OPNTable.broadWeight N j) ⌊Real.exp v⌋₊ := by
  let G := OPN.sieveSum (OPNTable.localWeight j) ⌊Real.exp v⌋₊
  let G' := OPN.sieveSum (OPNTable.broadWeight N j) ⌊Real.exp v⌋₊
  have hmin' (r : ℕ) (hr : r∈N.primeFactors) : (10:ℝ)^16≤r := by
    have hp : (0:ℝ)<r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).pos
    apply (OPN.exp482_ge_ten16.trans (Real.exp_le_exp.mpr (show (241/5:ℝ)≤6332/125 by norm_num))).trans
    exact (Real.exp_log hp) ▸ Real.exp_le_exp.mpr (hmin r hr)
  have h := OPNTable.broad_denominator_loss_from_ratio hRR hj hv hmin'
  have hl := strong_prime_loss_binned hj hn hv hV hmin
  have hJ : 0≤(j:ℝ)-1 := by rcases hj with rfl|rfl <;> norm_num
  have hF : 0≤(1005/1000:ℝ)*(j-1) := by positivity
  have hh := h.trans ((mul_le_mul_of_nonneg_left hl hF).trans
    (strong_broad_real_loss_certificate hn hj (strong_actualMass N j) (by simp [strong_actualMass]) hbound))
  have hb : 0<OPNTable.shift j := by rcases hj with rfl|rfl <;> norm_num [OPNTable.shift]
  have hG : 0<G := by
    have hG := OPNTable.restricted_denominator_from_theta hj
      (fun t ht => (OPNTable.theta_from_RR hRR hj ht).1)
      (OPNTable.theta_from_RR hRR hj le_rfl).2 hv
    exact (mul_pos (by rcases hj with rfl|rfl <;> norm_num)
      (Real.rpow_pos_of_pos (by linarith only [hv,hb,OPNTable.log_cutoffs.1] :
        0<v+OPNTable.shift j) _)).trans_le hG
  change (G-G')/G ≤ (strong_stepLoss strong_computedTrace j n:ℝ)/D at hh
  have hh' := (div_le_iff₀ hG).mp hh
  change (1-(strong_stepLoss strong_computedTrace j n:ℝ)/D)*G≤G'
  linarith only [hh']

#print axioms strong_denominator_retains_certificate
end NewBounds
