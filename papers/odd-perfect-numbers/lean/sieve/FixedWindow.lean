import OPNFinal

open Set MeasureTheory
namespace OPNTable
open NewBounds

def windowY : ℕ := 10^22
def windowZ : ℕ := 10^39
def windowT : ℕ := 3*10^50
def windowU : ℕ := 10^19

theorem log_nat_bracket {n l h : ℕ} (hn : 0<n)
    (hl : l≤(logsPure n).1) (hh : (logsPure n).2≤h) :
    (l:ℝ)/D ≤ Real.log (n:ℝ) ∧ Real.log (n:ℝ) ≤ (h:ℝ)/D := by
  have H := logsPure_enclosure hn
  have hD : (0:ℝ)<D := by norm_num [D]
  have hl' : (l:ℝ)≤((logsPure n).1:ℝ) := by exact_mod_cast hl
  have hh' : ((logsPure n).2:ℝ)≤(h:ℝ) := by exact_mod_cast hh
  exact ⟨(div_le_iff₀ hD).mpr (by simpa only [mul_comm] using hl'.trans H.1),
    (le_div_iff₀ hD).mpr (by simpa only [mul_comm] using H.2.trans hh')⟩

theorem window_log_inputs :
    (43749/1000:ℝ) ≤ Real.log (windowU:ℝ) ∧ (50:ℝ) ≤ Real.log (windowY:ℝ) ∧
    (89:ℝ) ≤ Real.log (windowZ:ℝ) ∧
    Real.log (windowT:ℝ)-Real.log (windowZ:ℝ) ≤ (2643/100:ℝ) ∧
    Real.log 39-Real.log 22 ≤ (57252/100000:ℝ) := by
  have get (n l h : ℕ) (hn : 0<n) (hl : l≤(logsPure n).1) (hh : (logsPure n).2≤h) :=
    log_nat_bracket hn hl hh
  have hU := get windowU 43749000000000000 43750000000000000 (by decide) (by native_decide) (by native_decide)
  have hY := get windowY 50656000000000000 50657000000000000 (by decide) (by native_decide) (by native_decide)
  have hZ := get windowZ 89800800000000000 89800900000000000 (by decide) (by native_decide) (by native_decide)
  have hT := get windowT 116227800000000000 116228000000000000 (by decide) (by native_decide) (by native_decide)
  have h39 := get 39 3663561646129000 3663561646131000 (by decide) (by native_decide) (by native_decide)
  have h22 := get 22 3091042453357000 3091042453359000 (by decide) (by native_decide) (by native_decide)
  norm_num [D] at hU hY hZ hT h39 h22
  refine ⟨hU.1,by linarith only [hY.1],by linarith only [hZ.1],by linarith only [hT.2,hZ.1],?_⟩
  linarith only [h39.2,h22.1]

end OPNTable

namespace OPNTable

/-- The external Mertens-type estimate from Dusart (2018), Theorem 5.6. -/
def DusartInput : Prop :=
  ∃ B : ℝ, ∀ x ≥ (2278383:ℝ),
    |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (p:ℝ)⁻¹)-Real.log (Real.log x)-B|
      ≤ (1/5:ℝ)/(Real.log x)^3

theorem window_small_mass (hDus : DusartInput) {N : ℕ}
    (hmin : ∀ p∈N.primeFactors, windowY≤p) :
    (∑ p ∈ N.primeFactors.filter (fun p => p≤windowZ), (p:ℝ)⁻¹) ≤ (57253/100000:ℝ) := by
  classical
  obtain ⟨B,hB⟩ := hDus
  have hY := hB windowY (by norm_num [windowY])
  have hZ := hB windowZ (by norm_num [windowZ])
  rw [Nat.floor_natCast] at hY hZ
  have hYp : ¬windowY.Prime := by
    intro h
    exact (by decide : (2:ℕ)≠windowY) (((Nat.dvd_prime h).mp (by decide : 2∣windowY)).resolve_left (by decide))
  let s := (Finset.Icc 1 windowY).filter Nat.Prime
  let t := (Finset.Icc 1 windowZ).filter Nat.Prime
  have hs : s⊆t := by
    intro p hp
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2.trans (by decide)⟩,hp⟩
  have hsub : N.primeFactors.filter (fun p => p≤windowZ) ⊆ t\s := by
    intro p hp
    obtain ⟨hpN,hpt⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpN
    have hpY := hmin p hpN
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.pos,hpt⟩,hpp⟩,?_⟩
    intro h
    have he := le_antisymm (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2 hpY
    exact hYp (he ▸ hpp)
  have hG := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => by positivity : ∀ p∈t\s, p∉N.primeFactors.filter (fun p => p≤windowZ) → 0≤(p:ℝ)⁻¹)
  have hS : (∑ p∈t\s,(p:ℝ)⁻¹)+(∑ p∈s,(p:ℝ)⁻¹) = ∑ p∈t,(p:ℝ)⁻¹ := Finset.sum_sdiff hs
  have hLy := window_log_inputs.2.1
  have hLz := window_log_inputs.2.2.1
  have heY : (1/5:ℝ)/(Real.log (windowY:ℝ))^3 ≤ (1/5:ℝ)/50^3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hLy _)
  have heZ : (1/5:ℝ)/(Real.log (windowZ:ℝ))^3 ≤ (1/5:ℝ)/89^3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hLz _)
  have hlogs : Real.log (Real.log (windowZ:ℝ))-Real.log (Real.log (windowY:ℝ)) =
      Real.log 39-Real.log 22 := by
    have hn : 0<Real.log (10:ℝ) := Real.log_pos (by norm_num)
    unfold windowZ windowY
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [Real.log_pow,Real.log_pow,Real.log_mul (by norm_num) hn.ne',Real.log_mul (by norm_num) hn.ne']
    norm_num only [Nat.cast_ofNat]
    ring
  have hY' := (neg_le_of_abs_le hY).trans' (neg_le_neg heY)
  have hZ' := (le_of_abs_le hZ).trans heZ
  change _ ≤ (∑ p∈t\s,(p:ℝ)⁻¹) at hG
  change -(1/5/50^3:ℝ) ≤ (∑ p∈s,(p:ℝ)⁻¹)-Real.log (Real.log (windowY:ℝ))-B at hY'
  change (∑ p∈t,(p:ℝ)⁻¹)-Real.log (Real.log (windowZ:ℝ))-B ≤ (1/5:ℝ)/89^3 at hZ'
  linarith only [hG,hS,hY',hZ',hlogs,window_log_inputs.2.2.2.2]

set_option exponentiation.threshold 1024 in
theorem window_denominator (hRR : RRBounds) {j : ℕ} (hj : j=3∨j=5) :
    (if j=3 then (670:ℝ) else 400) ≤ OPN.sieveSum (localWeight j) windowU := by
  have hU : (X:ℝ)≤windowU := by norm_num [X,windowU]
  have hu : 0<(windowU:ℝ) := by norm_num [windowU]
  have h := restricted_denominator_from_theta hj (fun t ht => (theta_from_RR hRR hj ht).1)
    (theta_from_RR hRR hj le_rfl).2 (Real.log_le_log (by norm_num [X]) hU)
  rw [Real.exp_log hu,Nat.floor_natCast] at h
  apply le_trans _ h
  have hv := window_log_inputs.1
  rcases hj with rfl|rfl
  · have hpow := Real.rpow_le_rpow (show (0:ℝ)≤43749/1000+3283/1000 by norm_num)
      (show (43749/1000+3283/1000:ℝ)≤Real.log (windowU:ℝ)+3283/1000 by linarith only [hv])
      (show (0:ℝ)≤399/200 by norm_num)
    have h670 : (670:ℝ)≤(311/1000)*(43749/1000+3283/1000)^(399/200:ℝ) := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (200:ℕ)≠0)).mp
      rw [mul_pow,← Real.rpow_natCast (_^(_:ℝ)) 200,← Real.rpow_mul (by norm_num)]
      rw [show ((399/200:ℝ)*(200:ℕ))=((399:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      norm_num [show (43749/1000+3283/1000:ℝ)=47032/1000 by norm_num]
    exact h670.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  · have hpow := Real.rpow_le_rpow (show (0:ℝ)≤43749/1000+3520/1000 by norm_num)
      (show (43749/1000+3520/1000:ℝ)≤Real.log (windowU:ℝ)+3520/1000 by linarith only [hv])
      (show (0:ℝ)≤399/200 by norm_num)
    have h400 : (400:ℝ)≤(18357/100000)*(43749/1000+3520/1000)^(399/200:ℝ) := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (200:ℕ)≠0)).mp
      rw [mul_pow,← Real.rpow_natCast (_^(_:ℝ)) 200,← Real.rpow_mul (by norm_num)]
      rw [show ((399/200:ℝ)*(200:ℕ))=((399:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      norm_num [show (43749/1000+3520/1000:ℝ)=47269/1000 by norm_num]
    exact h400.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))

#print axioms window_small_mass
#print axioms window_denominator
end OPNTable

open Set MeasureTheory
namespace OPNTable
open NewBounds

theorem window_count (hRR : RRBounds) (hLS : OPN.LargeSieveInput)
    {N q j : ℕ} {E : Finset ℕ} (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N)
    (ho : ¬2∣N) (hj : j=3∨j=5)
    (hmin : ∀ p∈N.primeFactors, windowY≤p) {t : ℝ} (ht : (windowZ:ℝ)≤t) :
    ((OPN.countMode N q j 1 E t).card:ℝ) ≤
      (t+(windowU:ℝ)^2)/(if j=3 then 670 else 400) := by
  classical
  let u := windowU
  let P := OPN.countMode N q j 1 E t
  have ht0 : 0≤t := (by norm_num [windowZ] : (0:ℝ)≤windowZ).trans ht
  let G := OPN.sieveSum (localWeight j) u
  have hG : (if j=3 then (670:ℝ) else 400)≤G := window_denominator hRR hj
  have hden : 0<(if j=3 then (670:ℝ) else 400) := by split_ifs <;> norm_num
  have hG0 := hden.trans_le hG
  have hrN (r : ℕ) (hr : r≤u) : r∉N.primeFactors := by
    intro h
    have hh : windowY≤windowU := (hmin r h).trans hr
    exact (by decide : ¬windowY≤windowU) hh
  let bad := OPN.broadGoodResidues N j
  let a := fun r => ((bad r).card:ℝ)/((r:ℝ)-(bad r).card)
  have ha : OPN.sieveSum a u = G := by
    apply sieveSum_congr_primes
    intro r hr hru
    change ((OPN.broadGoodResidues N j r).card:ℝ)/((r:ℝ)-(OPN.broadGoodResidues N j r).card) = _
    rw [OPN.broad_good_card hj hr,if_neg (hrN r hru)]
    rfl
  have hB (r : ℕ) (hr : r.Prime) (hru : r≤u) :
      bad r ⊆ Finset.range r ∧ (bad r).card<r := by
    refine ⟨Finset.filter_subset _ _,?_⟩
    change (OPN.broadGoodResidues N j r).card<r
    rw [OPN.broad_good_card hj hr,if_neg (hrN r hru)]
    exact localCount_lt hj hr
  have hi := hLS 1 ⌊t⌋₊ u bad hB
  let S := (Finset.Icc 1 ⌊t⌋₊).filter (fun p => ∀ r : ℕ, r.Prime → r≤u → p%r∉bad r)
  have hPS : P⊆S := by
    intro p hp
    have ⟨hpa,_,hpt⟩ := Finset.mem_filter.mp hp
    have hpN := (Finset.mem_filter.mp hpa).1
    have hprime := Nat.prime_of_mem_primeFactors hpN
    have hU : u<p := (by decide : windowU<windowY).trans_le (hmin p hpN)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.pos,(Nat.le_floor_iff ht0).mpr hpt⟩,
      OPN.broad_retained_prime hN hperf ho hj hpa hU⟩
  have hh : (P.card:ℝ)≤(S.card:ℝ) := by exact_mod_cast Finset.card_le_card hPS
  change (S.card:ℝ)≤_ /OPN.sieveSum a u at hi
  rw [ha,Nat.card_Icc,show (⌊t⌋₊+1-1:ℕ)=⌊t⌋₊ by omega] at hi
  apply (hh.trans hi).trans
  exact div_le_div₀ (by positivity) (add_le_add_left (Nat.floor_le ht0) _) hden hG

theorem window_integral_bound :
    (∫ t in Ioc (windowZ:ℝ) (windowT:ℝ),
      (t+(windowU:ℝ)^2)/250*(t^2)⁻¹) ≤ (2653/25000:ℝ) := by
  have hz : (0:ℝ)<windowZ := by norm_num [windowZ]
  have ht : (0:ℝ)<windowT := by norm_num [windowT]
  have hzt : (windowZ:ℝ)≤windowT := by norm_num [windowZ,windowT]
  let Z := (windowZ:ℝ)
  let T := (windowT:ℝ)
  let f := fun t : ℝ => t⁻¹
  let g := fun t : ℝ => (windowU:ℝ)^2*(t^2)⁻¹
  have hF : IntervalIntegrable f volume Z T :=
    (continuousOn_id.inv₀ (fun x hx => (hz.trans_le ((uIcc_of_le hzt) ▸ hx).1).ne')).intervalIntegrable
  have hG : IntervalIntegrable g volume Z T :=
    (continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ (fun x hx =>
      (sq_pos_of_pos (hz.trans_le ((uIcc_of_le hzt) ▸ hx).1)).ne'))).intervalIntegrable
  have he : (∫ t in Ioc Z T, (t+(windowU:ℝ)^2)/250*(t^2)⁻¹) =
      (1/250:ℝ)*((∫ t in Ioc Z T, f t)+(∫ t in Ioc Z T, g t)) := by
    calc
      _ = ∫ t in Ioc Z T, (1/250:ℝ)*(f t+g t) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        unfold f g
        field_simp [(hz.trans ht.1).ne']
        <;> ring
      _ = _ := by
        rw [integral_const_mul,integral_add hF.1 hG.1]
  change _ ≤ (2653/25000:ℝ)
  rw [he]
  have hf' : (∫ t in Ioc Z T, f t) = Real.log T-Real.log Z := by
    unfold f
    rw [← intervalIntegral.integral_of_le hzt,integral_inv_of_pos hz ht,Real.log_div ht.ne' hz.ne']
  have hG' : (∫ t in Ioc Z T, g t) ≤ (1/10:ℝ) := by
    unfold g
    rw [integral_const_mul]
    have hI : IntegrableOn (fun x : ℝ => (x^2)⁻¹) (Ioi Z) := by
      apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hz).congr_fun
      · intro t ht
        change t^(-2:ℝ) = (t^2)⁻¹
        rw [show (-2:ℝ)= -(2:ℝ) by norm_num,Real.rpow_neg (hz.trans ht).le]
        norm_num
      · exact measurableSet_Ioi
    have hsub : Ioc Z T ⊆ Ioi Z := fun _ h => h.1
    have hb := setIntegral_mono_set hI
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun t _ => inv_nonneg.mpr (sq_nonneg t)))
      hsub.eventuallySubset
    rw [OPN.reciprocal_integral Z hz] at hb
    apply le_trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
    norm_num [Z,windowZ,windowU]
  rw [hf']
  have hlog := window_log_inputs.2.2.2.1
  change Real.log T-Real.log Z ≤ (2643/100:ℝ) at hlog
  linarith only [hG',hlog]

#print axioms window_count
#print axioms window_integral_bound
end OPNTable

open Set MeasureTheory
namespace OPNTable
open NewBounds

noncomputable def windowRemainder (s : Finset ℕ) : ℝ :=
  ∑ p∈s.filter (fun p => windowZ<p), max ((p:ℝ)⁻¹-(windowT:ℝ)⁻¹) 0

theorem window_remainder_integral (s : Finset ℕ) :
    windowRemainder s = ∫ t in Ioc (windowZ:ℝ) (windowT:ℝ),
      OPN.weightedCount (s.filter (fun p => windowZ<p)) t := by
  classical
  let F := s.filter (fun p => windowZ<p)
  let B := F.filter (fun p => p≤windowT)
  have hZ : (0:ℝ)<windowZ := by norm_num [windowZ]
  have hZT : (windowZ:ℝ)≤windowT := by norm_num [windowZ,windowT]
  have hMin : ∀ p∈B,(windowZ:ℝ)≤p := by
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.le
  have hMax : ∀ p∈B,(p:ℝ)≤windowT := by
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2
  have h1 := OPN.reciprocal_window B hZ hMin hMax hZT
  have hsum : windowRemainder s =
      (∑ p∈B,(p:ℝ)⁻¹)- (B.card:ℝ)*(windowT:ℝ)⁻¹ := by
    unfold windowRemainder
    change (∑ p∈F, _) = _
    rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
    have hh : (∑ p∈B,((p:ℝ)⁻¹-(windowT:ℝ)⁻¹)) = ∑ p∈F, if p≤windowT then (p:ℝ)⁻¹-(windowT:ℝ)⁻¹ else 0 := Finset.sum_filter (fun p => p≤windowT) _
    rw [hh]
    apply Finset.sum_congr rfl
    intro p hp
    have hp0 : (0:ℝ)<p := by
      have hh := (Finset.mem_filter.mp hp).2
      exact_mod_cast ((by decide : 0<windowZ).trans hh)
    by_cases hh : p≤windowT
    · rw [if_pos hh,max_eq_left]
      exact sub_nonneg.mpr (inv_anti₀ hp0 (by exact_mod_cast hh))
    · rw [if_neg hh,max_eq_right]
      exact sub_nonpos.mpr (inv_anti₀ (by norm_num [windowT]) (by exact_mod_cast (lt_of_not_ge hh).le))
  rw [hsum,h1,add_sub_cancel_right]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change OPN.weightedCount B t=OPN.weightedCount F t
  rw [OPN.weightedCount_eq_card,OPN.weightedCount_eq_card]
  have he : B.filter (fun p : ℕ => (p:ℝ)<t) = F.filter (fun p : ℕ => (p:ℝ)<t) := by
    ext p
    simp only [B,Finset.mem_filter]
    constructor
    · tauto
    · rintro ⟨hp,hpt⟩
      exact ⟨⟨hp,by exact_mod_cast hpt.le.trans ht.2⟩,hpt⟩
  rw [he]

theorem window_remainder_bound (hRR : RRBounds) (hLS : OPN.LargeSieveInput)
    {N q : ℕ} {E : Finset ℕ}
    (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N) (ho : ¬2∣N)
    (hmin : ∀ p∈N.primeFactors, windowY≤p) :
    windowRemainder (selectedMode N q 1 E) ≤ (2653/25000:ℝ) := by
  classical
  rw [window_remainder_integral]
  let s := (selectedMode N q 1 E).filter (fun p => windowZ<p)
  have hZ : (0:ℝ)<windowZ := by norm_num [windowZ]
  have hZT : (windowZ:ℝ)≤windowT := by norm_num [windowZ,windowT]
  have hi := (OPN.step_count_integrable s hZ (fun p hp => by
    exact_mod_cast (Finset.mem_filter.mp hp).2.le)).mono_set
      (show Ioc (windowZ:ℝ) windowT ⊆ Ioi (windowZ:ℝ) from fun _ ht => ht.1)
  have hf : IntegrableOn (fun t : ℝ => (t+(windowU:ℝ)^2)/250*(t^2)⁻¹)
      (Ioc (windowZ:ℝ) (windowT:ℝ)) := by
    have hh : ContinuousOn (fun t : ℝ => (t+(windowU:ℝ)^2)/250*(t^2)⁻¹)
       (Icc (windowZ:ℝ) (windowT:ℝ)) := by
      apply (((continuous_id.add continuous_const).div_const _).continuousOn).mul
      apply (continuousOn_id.pow 2).inv₀
      intro x hx
      exact (sq_pos_of_pos (hZ.trans_le hx.1)).ne'
    exact (hh.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  apply le_trans _ window_integral_bound
  apply setIntegral_mono_on hi hf measurableSet_Ioc
  intro t ht
  have hC3 := window_count (q := q) (E := E) hRR hLS hN hperf ho (Or.inl rfl) hmin ht.1.le
  have hC5 := window_count (q := q) (E := E) hRR hLS hN hperf ho (Or.inr rfl) hmin ht.1.le
  have hC : ((OPN.countMode N q 3 1 E t).card:ℝ)+((OPN.countMode N q 5 1 E t).card:ℝ) ≤
      (t+(windowU:ℝ)^2)/250 := by
    have hh : 0≤t+(windowU:ℝ)^2 := add_nonneg (hZ.trans ht.1).le (sq_nonneg _)
    norm_num only [if_pos rfl,if_neg (by decide : (5:ℕ)≠3),ite_true,ite_false] at hC3 hC5
    have h := add_le_add hC3 hC5
    refine h.trans ?_
    have hc : (1/(670:ℝ)+1/400) ≤ 1/250 := by norm_num
    have hh' := mul_le_mul_of_nonneg_right hc hh
    convert hh' using 1 <;> ring
  change OPN.weightedCount s t ≤ _
  rw [OPN.weightedCount_eq_card]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ hC
  have hsub : s.filter (fun p : ℕ => (p:ℝ)<t) ⊆
      (selectedMode N q 1 E).filter (fun p : ℕ => (p:ℝ)≤t) := by
    intro p hp
    have ⟨hpS,hpt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpS).1,hpt.le⟩
  exact_mod_cast (Finset.card_le_card hsub).trans_eq selected_count_split

#print axioms window_remainder_bound
end OPNTable

namespace OPNTable
open NewBounds

/-- The separate fixed-level alternative in the follow-on note. -/
theorem fixed_window_alternative (hRR : RRBounds) (hLS : OPN.LargeSieveInput)
    (hDus : DusartInput) {N q : ℕ} (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N)
    (ho : ¬2∣N) (hmin : ∀ p∈N.primeFactors, windowY≤p) :
    (10^48:ℕ)<N.primeFactors.card ∨
      (10^37:ℕ)<(N.primeFactors.filter (fun p =>
        p≠q ∧ ¬3 ∣ N.factorization p+1 ∧ ¬5 ∣ N.factorization p+1 ∧ windowZ<p ∧ p≤windowT)).card := by
  classical
  by_contra! h
  let E := N.primeFactors.filter (fun p => p≠q ∧ ¬3 ∣ N.factorization p+1 ∧ ¬5 ∣ N.factorization p+1)
  let S := selectedMode N q 1 E
  let W := E.filter (fun p => windowZ<p ∧ p≤windowT)
  let F := N.primeFactors.filter (fun p => p≤windowZ)
  let L := N.primeFactors.filter (fun p => windowZ<p)
  have hclass (p : ℕ) (hp : p∈N.primeFactors) (hq : p≠q) (he : p∉E) :
      3 ∣ N.factorization p+1 ∨ 5 ∣ N.factorization p+1 := by
    by_contra! h
    exact he (Finset.mem_filter.mpr ⟨hp,hq,h⟩)
  have hSe : S=(N.primeFactors.erase q)\E := by
    unfold S selectedMode
    rw [OPN.broadAssigned_partition hclass]
    simp [Nat.mod_one]
  have hF := window_small_mass hDus hmin
  have hR := window_remainder_bound (q := q) (E := E) hRR hLS hN hperf ho hmin
  have hWc : W.card≤10^37 := by
    have he : W=N.primeFactors.filter (fun p =>
        p≠q ∧ ¬3 ∣ N.factorization p+1 ∧ ¬5 ∣ N.factorization p+1 ∧ windowZ<p ∧ p≤windowT) := by
      ext p
      simp only [W,E,Finset.mem_filter]
      tauto
    rw [he]
    exact h.2
  have hW : (∑ p∈W,(p:ℝ)⁻¹) ≤ (1/100:ℝ) := by
    have hh : (W.card:ℝ)≤(10:ℝ)^37 := by exact_mod_cast hWc
    calc
      _ ≤ ∑ _p∈W,(windowZ:ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        exact inv_anti₀ (by norm_num [windowZ]) (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.le)
      _ = (W.card:ℝ)*(windowZ:ℝ)⁻¹ := by simp
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr (Nat.cast_nonneg _ : (0:ℝ)≤windowZ))
        norm_num [windowZ] at hh
        simpa [windowZ,one_div] using hh
  have hK : (N.primeFactors.card:ℝ)*(windowT:ℝ)⁻¹ ≤ 1/300 := by
    have hh : (N.primeFactors.card:ℝ) ≤ (10:ℝ)^48 := by exact_mod_cast h.1
    have hb := mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr (Nat.cast_nonneg _ : (0:ℝ)≤windowT))
    norm_num [windowT] at hb
    simpa [windowT,one_div] using hb
  let D' := fun p : ℕ => max ((p:ℝ)⁻¹-(windowT:ℝ)⁻¹) 0
  have hq : (if q∈L then D' q else 0)≤1/(10^22:ℝ) := by
    split_ifs with hh
    · have hqN := (Finset.mem_filter.mp hh).1
      have hqL := inv_anti₀ (by norm_num [windowY]) (by exact_mod_cast hmin q hqN : (windowY:ℝ)≤q)
      unfold D'
      apply max_le
      · have hnn : 0≤(windowT:ℝ)⁻¹ := by positivity
        unfold windowY at hqL
        rw [one_div]
        push_cast at hqL
        linarith only [hnn,hqL]
      · positivity
    · positivity
  have hSplit : (∑ p∈L,D' p) ≤
      windowRemainder S+(∑ p∈W,(p:ℝ)⁻¹)+(if q∈L then D' q else 0) := by
    calc
      _ ≤ ∑ p∈L, ((if p∈S then D' p else 0)+(if p∈W then (p:ℝ)⁻¹ else 0)+
            (if p=q then D' p else 0)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpN := (Finset.mem_filter.mp hp).1
        have hpZ := (Finset.mem_filter.mp hp).2
        have hn : 0≤D' p := le_max_right _ _
        have hn' : 0≤(p:ℝ)⁻¹ := by positivity
        by_cases hpq : p=q
        · rw [if_pos hpq]
          have hA : 0≤ (if p∈S then D' p else 0)+(if p∈W then (p:ℝ)⁻¹ else 0) := by
            split_ifs <;> positivity
          linarith only [hA]
        · rw [if_neg hpq,add_zero]
          by_cases hpE : p∈E
          · by_cases hpt : p≤windowT
            · rw [if_pos (Finset.mem_filter.mpr ⟨hpE,hpZ,hpt⟩)]
              have hD : D' p≤(p:ℝ)⁻¹ := max_le (sub_le_self _ (by positivity)) hn'
              have ha : 0≤(if p∈S then D' p else 0) := by split_ifs <;> positivity
              linarith only [hD,ha]
            · have hpT : (windowT:ℝ)≤p := by exact_mod_cast (lt_of_not_ge hpt).le
              have h0 : D' p=0 := max_eq_right (sub_nonpos.mpr (inv_anti₀ (by norm_num [windowT]) hpT))
              rw [h0]
              split_ifs <;> positivity
          · have hpS : p∈S := hSe.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hpq,hpN⟩,hpE⟩
            rw [if_pos hpS]
            have hA : 0≤(if p∈W then (p:ℝ)⁻¹ else 0) := by split_ifs <;> positivity
            linarith only [hA]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
          Finset.sum_ite_eq']
        have hS' : L.filter (fun p => p∈S) = S.filter (fun p => windowZ<p) := by
          ext p
          simp only [L,Finset.mem_filter]
          constructor
          · tauto
          · rintro ⟨hp,hz⟩
            have hpn := (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hSe ▸ hp)).1).2
            exact ⟨⟨hpn,hz⟩,hp⟩
        rw [hS']
        apply add_le_add_left (add_le_add_right ?_ _) _
        change (∑ p∈L.filter (fun p => p∈W),(p:ℝ)⁻¹) ≤ _
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hp => (Finset.mem_filter.mp hp).2) (fun _ _ _ => by positivity)
  have hL : (∑ p∈L,(p:ℝ)⁻¹) ≤ (N.primeFactors.card:ℝ)*(windowT:ℝ)⁻¹ + ∑ p∈L,D' p := by
    calc
      _ ≤ ∑ p∈L, ((windowT:ℝ)⁻¹+D' p) := Finset.sum_le_sum fun p _ => by
        have hh := le_max_left ((p:ℝ)⁻¹-(windowT:ℝ)⁻¹) 0
        change _ ≤ _ + D' p
        linarith only [hh]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
        apply add_le_add_left
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hsum := Finset.sum_filter_add_sum_filter_not N.primeFactors (fun p => p≤windowZ) (fun p : ℕ => (p:ℝ)⁻¹)
  simp only [not_le] at hsum
  change (∑ p∈F,(p:ℝ)⁻¹)+(∑ p∈L,(p:ℝ)⁻¹) = _ at hsum
  have hperfL := OPN.perfect_log_abundancy hN hperf
  have hcor := OPN.reciprocal_correction_bound N.primeFactors windowY (by norm_num [windowY]) hmin
  norm_num only [windowY,Nat.cast_ofNat,show (10:ℝ)^22=10000000000000000000000 by norm_num] at hcor
  norm_num only [windowY,show (10:ℝ)^22=10000000000000000000000 by norm_num] at hq
  linarith only [hF,hR,hW,hK,hq,hSplit,hL,hsum,hperfL,hcor,Real.log_two_gt_d9]

#print axioms fixed_window_alternative
end OPNTable
