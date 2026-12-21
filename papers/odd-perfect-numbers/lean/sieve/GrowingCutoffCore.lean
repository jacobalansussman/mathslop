import FixedWindow
import StrongerResult

namespace OPN

theorem rootSum_cast_any {r j p : ℕ} :
    (rootSum j p:ZMod r) = ∑ k ∈ Finset.range j,(p:ZMod r)^k :=
  OPNTable.rootSum_cast

theorem rootSum_modulus_diagonal {N p j : ℕ} (hN : N≠0)
    (hperf : ArithmeticFunction.sigma 1 N=2*N) (hp : p∈N.primeFactors) (ho : ¬2∣N)
    (hjodd : j%2=1) (hjN : ¬j∣N) (hj : j∣N.factorization p+1) : p%j≠1 := by
  intro h
  have hr : j∣rootSum j p := by
    rw [Nat.dvd_iff_mod_eq_zero,← rootSum_mod,h]
    simp [rootSum]
  exact hjN (hr.trans (rootSum_dvd_perfect hN hperf hp ho hjodd hj))

theorem odd_root_order {j r p : ℕ} (hj : j.Prime) (hr : r.Prime)
    (hneq : r≠j) (hroot : r∣rootSum j p) : orderOf (p:ZMod r)=j := by
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : Fact j.Prime := ⟨hj⟩
  have hzero : (∑ k ∈ Finset.range j,(p:ZMod r)^k)=0 := by
    rw [← rootSum_cast_any]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hroot
  have h1 : (p:ZMod r)≠1 := by
    intro hh
    rw [hh] at hzero
    have hz : (j:ZMod r)=0 := by simpa using hzero
    have hdiv := (ZMod.natCast_eq_zero_iff j r).mp hz
    exact hneq (((Nat.dvd_prime hj).mp hdiv).resolve_left hr.ne_one)
  have hh := geom_sum_mul (p:ZMod r) j
  rw [hzero,zero_mul] at hh
  exact orderOf_eq_prime (sub_eq_zero.mp hh.symm) h1

theorem prime_receiver_congruence {j r p : ℕ} (hj : j.Prime) (hr : r.Prime)
    (hneq : r≠j) (hroot : r∣rootSum j p) : r%j=1 := by
  haveI : Fact r.Prime := ⟨hr⟩
  have hf := odd_root_order hj hr hneq hroot
  have h0 : (p:ZMod r)≠0 := by
    have hz := (ZMod.natCast_eq_zero_iff (rootSum j p) r).mpr hroot
    rw [rootSum_cast_any] at hz
    intro h
    rw [h] at hz
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne_zero
    simp [Finset.sum_range_succ'] at hz
  have hd : j∣r-1 := hf ▸ ZMod.orderOf_dvd_card_sub_one h0
  have h' := (Nat.modEq_iff_dvd' hr.one_lt.le).mpr hd
  exact (show r%j=1%j from h'.symm).trans (Nat.mod_eq_of_lt hj.one_lt)

/-- A first crossing is impossible if every candidate crossing would
have mass strictly below the crossing threshold. This checks the finite
logical step; estimates supplying the bound are separate. -/
theorem no_first_crossing {ι α : Type*} [LinearOrder α] (s : Finset α)
    (A : ι → α → ℝ)
    (h : ∀ t∈s, (∀ r∈s, r<t → ∀ i, A i r<1) → ∀ i, A i t<1) :
    ∀ t∈s, ∀ i, A i t<1 := by
  classical
  by_contra! hh
  let bad := s.filter (fun t => ∃ i, 1≤A i t)
  obtain ⟨t,ht,i,hi⟩ := hh
  have hne : bad.Nonempty := ⟨t,Finset.mem_filter.mpr ⟨ht,i,hi⟩⟩
  let a := bad.min' hne
  obtain ⟨ha,iad,hbad⟩ := Finset.mem_filter.mp (bad.min'_mem hne)
  apply not_lt_of_ge hbad
  apply h a ha _ iad
  intro r hr hra i
  by_contra! hc
  have hmem : r∈bad := Finset.mem_filter.mpr ⟨hr,i,hc⟩
  exact hra.not_ge (bad.min'_le r hmem)

theorem overlap_mass_bound {w H M : ℝ}
    (hw : 256≤w) (hH : 0≤H) (hM : 0≤M) (hM1 : M≤1)
    (hc : (w*H/8)^2≤M*(2*w*(H+H^2))) :
    H≤256*M/w := by
  by_cases h : H=0
  · rw [h]
    positivity
  have h0 : 0<w*H := mul_pos (by linarith) (lt_of_le_of_ne hH (Ne.symm h))
  have h' : w*H≤128*M*(1+H) := by
    apply (le_of_mul_le_mul_left _ h0)
    nlinarith only [hc]
  have hM' := mul_le_mul_of_nonneg_right hM1 hH
  have hw' := mul_le_mul_of_nonneg_right hw hH
  apply (le_div_iff₀ (by linarith : 0<w)).mpr
  linarith only [h',hM',hw']

#print axioms prime_receiver_congruence
#print axioms no_first_crossing
#print axioms overlap_mass_bound
end OPN

open Set MeasureTheory
namespace OPN

theorem log_overlap_window {v : ℝ} (hv : 0<v) :
    (∫ w in Ioc v (4*v), w⁻¹) = Real.log 4 := by
  have h : v≤4*v := by linarith
  rw [← intervalIntegral.integral_of_le h,integral_inv_of_pos hv (by positivity),
    show 4*v/v=4 by field_simp [hv.ne']]

/-- A point of log-height v is charged only on [v,4v]. Thus the
integral of the overlap mass divided by w is at most total mass times log 4. -/
theorem overlap_scale_sum {ι : Type*} (s : Finset ι) (height mass : ι → ℝ)
    (hh : ∀ p∈s, 0<height p) (hm : ∀ p∈s, 0≤mass p) :
    (∫ w in Ioi (0:ℝ), ∑ p∈s, (Ioc (height p) (4*height p)).indicator
      (fun t => mass p*t⁻¹) w) = (∑ p∈s,mass p)*Real.log 4 := by
  classical
  have hI (p : ι) (hp : p∈s) : IntegrableOn ((Ioc (height p) (4*height p)).indicator
      (fun t => mass p*t⁻¹)) (Ioi (0:ℝ)) := by
    apply Integrable.integrableOn
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    have ha : height p≤4*height p := by linarith only [hh p hp]
    have hi : ContinuousOn (fun t : ℝ => mass p*t⁻¹) (Icc (height p) (4*height p)) :=
      continuousOn_const.mul (continuousOn_id.inv₀ fun t ht => ((hh p hp).trans_le ht.1).ne')
    exact (hi.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [integral_finsetSum _ hI,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hs : Ioc (height p) (4*height p) ⊆ Ioi (0:ℝ) := fun t ht => (hh p hp).trans ht.1
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr hs,integral_const_mul,log_overlap_window (hh p hp)]

/-- Markov's counting argument in the good-label selection step. -/
theorem bad_labels_bound {ι : Type*} (s : Finset ι) (e : ι → ℝ) {threshold : ℝ}
    (ht : 0<threshold) :
    ((s.filter (fun j => threshold < |e j|)).card:ℝ)*threshold ≤ ∑ j∈s, |e j| := by
  classical
  calc
    _ = ∑ _j∈s.filter (fun j => threshold < |e j|), threshold := by simp [nsmul_eq_mul]
    _ ≤ ∑ j∈s.filter (fun j => threshold < |e j|), |e j| := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)

#print axioms overlap_scale_sum
#print axioms bad_labels_bound
end OPN

namespace OPN

/-- The overlap inequality is verified from actual finite sets of labels
and primes, with the progression estimates explicit. -/
theorem exceptional_labels_from_second_moment
    (P all J : Finset ℕ) (hP : P⊆all) (m : ℕ→ℝ) (hm : ∀ p, 0≤m p)
    {w B : ℝ} (hw : 256≤w) (hB : 0≤B)
    (hJ : ∀ j∈J, 1<(j:ℝ) ∧ (j:ℝ)-1≤B)
    (hM : (∑ p∈P,m p)≤1)
    (hdense : ∀ j∈J, w/(8*((j:ℝ)-1)) ≤ ∑ p∈P.filter (fun p => p%j=1),m p)
    (hdiag : ∀ j∈J, (∑ p∈all.filter (fun p => p%j=1),m p) ≤ 2*w/((j:ℝ)-1))
    (hcross : ∀ j∈J, ∀ k∈J, j≠k →
      (∑ p∈all.filter (fun p => p%j=1 ∧ p%k=1),m p) ≤
        2*w/(((j:ℝ)-1)*((k:ℝ)-1))) :
    (J.card:ℝ) ≤ 256*B*(∑ p∈P,m p)/w := by
  classical
  let a := fun j : ℕ => ((j:ℝ)-1)⁻¹
  let H := ∑ j∈J, a j
  let M := ∑ p∈P,m p
  let F := fun p : ℕ => ∑ j∈J, if p%j=1 then (1:ℝ) else 0
  let d := fun j p : ℕ => if p%j=1 then (1:ℝ) else 0
  have ha (j : ℕ) (hj : j∈J) : 0≤a j := inv_nonneg.mpr (sub_nonneg.mpr (hJ j hj).1.le)
  have hH : 0≤H := Finset.sum_nonneg ha
  have hMM : 0≤M := Finset.sum_nonneg fun p _ => hm p
  have hF (p : ℕ) : 0≤F p := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hL : w*H/8 ≤ ∑ p∈P,F p*m p := by
    have he : (∑ p∈P,F p*m p) = ∑ j∈J,∑ p∈P.filter (fun p => p%j=1),m p := by
      unfold F
      simp only [Finset.sum_mul,Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> simp
    rw [he]
    unfold H a
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    simpa only [div_eq_mul_inv,mul_inv_rev,mul_comm,mul_assoc,mul_left_comm] using hdense j hj
  have hCS : (∑ p∈P,F p*m p)^2 ≤ M*(∑ p∈P,F p^2*m p) := by
    unfold M
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun p _ => hm p
    · exact fun p _ => mul_nonneg (sq_nonneg _) (hm p)
    · intro p _
      apply le_of_eq
      ring
  have h2 : (∑ p∈all,F p^2*m p) ≤ 2*w*(H+H^2) := by
    have he : (∑ p∈all,F p^2*m p) =
        ∑ j∈J,∑ k∈J,∑ p∈all.filter (fun p => p%j=1 ∧ p%k=1),m p := by
      unfold F
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum,Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro p _
      by_cases h1 : p%j=1 <;> by_cases h2 : p%k=1 <;> simp [h1,h2]
    rw [he]
    have HH : (∑ j∈J,∑ k∈J,2*w*(a j*a k + if j=k then a j else 0)) =
        2*w*(H+H^2) := by
      have hh (j : ℕ) (hj : j∈J) :
          (∑ k∈J,2*w*(a j*a k + if j=k then a j else 0)) =
          2*w*(a j*H+a j) := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
        rw [show (∑ k∈J,if j=k then a j else 0)=a j by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk
            simp [Ne.symm hk]
          · intro hk
            exact (hk hj).elim]
      rw [Finset.sum_congr rfl hh,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul]
      unfold H
      ring
    rw [← HH]
    apply Finset.sum_le_sum
    intro j hj
    apply Finset.sum_le_sum
    intro k hk
    by_cases h : j=k
    · subst k
      simp only [and_self,if_true]
      apply (hdiag j hj).trans
      have hw0 : 0≤2*w := by linarith
      have hh := mul_le_mul_of_nonneg_left (show a j≤a j*a j+a j by nlinarith only [mul_nonneg (ha j hj) (ha j hj)]) hw0
      simpa only [a,div_eq_mul_inv] using hh
    · rw [if_neg h,add_zero]
      simpa only [a,div_eq_mul_inv,mul_inv_rev,mul_comm,mul_assoc,mul_left_comm] using hcross j hj k hk h
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg hP
    (fun p _ _ => mul_nonneg (sq_nonneg (F p)) (hm p))
  have hL' := pow_le_pow_left₀ (show 0≤w*H/8 by positivity) hL 2
  have h := hL'.trans (hCS.trans (mul_le_mul_of_nonneg_left (h3.trans h2) hMM))
  have hHH := overlap_mass_bound hw hH hMM hM h
  have hCard : (J.card:ℝ)≤B*H := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ _j∈J,(1:ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        unfold a
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ (sub_pos.mpr (hJ j hj).1)).mpr (by simpa using (hJ j hj).2)
  apply hCard.trans
  convert mul_le_mul_of_nonneg_left hHH hB using 1 <;> ring

#print axioms exceptional_labels_from_second_moment
end OPN

open Set MeasureTheory
namespace OPN

/-- The analytic summation in the growing-cutoff overlap argument.
Assumptions are pointwise and expose the progression-dependent bound. -/
theorem integrate_many_overlap_losses {ι : Type*} (J : Finset ι) (A : ι→ℝ→ℝ)
    (m : ℝ→ℝ) {B : ℝ} (hB : 0≤B) (hJ : (J.card:ℝ)≤B)
    (hA : ∀ j∈J, Measurable (A j))
    (hAm : ∀ j∈J, ∀ w≥0, A j w≤w+1)
    (hm : IntegrableOn m (Ioi 256)) (hm0 : ∀ w∈Ioi (256:ℝ),0≤m w)
    (hmI : (∫ w in Ioi (256:ℝ),m w)≤Real.log 4)
    (hJlarge : ∀ w≥256, ((J.filter (fun j => w/2≤A j w)).card:ℝ)≤256*B*m w) :
    (∫ w in Ioi (0:ℝ), ∑ j∈J,Real.exp (A j w-w)) ≤
      B*(256*Real.exp 1 + 256*Real.exp 1*Real.log 4+2) := by
  classical
  let F := fun w : ℝ => ∑ j∈J, Real.exp (A j w-w)
  let G := fun w : ℝ => (Ioc (0:ℝ) 256).indicator (fun _ => B*Real.exp 1) w +
    (Ioi (256:ℝ)).indicator (fun x => 256*B*Real.exp 1*m x+B*Real.exp (-x/2)) w
  have hG0 : Integrable ((Ioc (0:ℝ) 256).indicator (fun _ => B*Real.exp 1)) := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact integrableOn_const (by simp)
  have hGexp : IntegrableOn (fun w : ℝ => Real.exp (-w/2)) (Ioi (256:ℝ)) := by
    have h := integrableOn_exp_mul_Ioi (a := -1/2) (c := 256) (by norm_num : (-1/2:ℝ)<0)
    convert h using 1
    funext w
    congr 1
    ring
  have hG1 : Integrable ((Ioi (256:ℝ)).indicator
    (fun x => 256*B*Real.exp 1*m x+B*Real.exp (-x/2))) := by
    apply (integrable_indicator_iff measurableSet_Ioi).mpr
    exact (hm.const_mul _).add (hGexp.const_mul _)
  have hGi : IntegrableOn G (Ioi 0) := (hG0.add hG1).integrableOn
  have hpoint (w : ℝ) (hw : w∈Ioi (0:ℝ)) : F w≤G w := by
    by_cases h : w≤256
    · unfold G
      rw [indicator_of_mem (show w∈Ioc (0:ℝ) 256 from ⟨hw,h⟩),indicator_of_notMem
        (show w∉Ioi (256:ℝ) from not_lt_of_ge h),add_zero]
      calc
        _ ≤ ∑ _j∈J, Real.exp 1 := Finset.sum_le_sum fun j hj =>
          Real.exp_le_exp.mpr (by linarith only [hAm j hj w hw.le])
        _ = (J.card:ℝ)*Real.exp 1 := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hJ (Real.exp_pos _).le
    · have hw' : w∈Ioi (256:ℝ) := lt_of_not_ge h
      unfold G
      rw [indicator_of_notMem (show w∉Ioc (0:ℝ) 256 from fun h' => h h'.2),indicator_of_mem hw',zero_add]
      let K := J.filter (fun j => w/2≤A j w)
      have hK : K⊆J := Finset.filter_subset _ _
      have hsplit : (∑ j∈J \ K,Real.exp (A j w-w))+(∑ j∈K,Real.exp (A j w-w))=F w :=
        Finset.sum_sdiff hK
      have hag : (∑ j∈K,Real.exp (A j w-w)) ≤ 256*B*Real.exp 1*m w := by
        calc
          _ ≤ ∑ _j∈K,Real.exp 1 := Finset.sum_le_sum fun j hj =>
            Real.exp_le_exp.mpr (by linarith only [hAm j (hK hj) w hw.le])
          _ = (K.card:ℝ)*Real.exp 1 := by simp [nsmul_eq_mul]
          _ ≤ _ := by
            have h := mul_le_mul_of_nonneg_right (hJlarge w hw'.le) (Real.exp_pos 1).le
            change (K.card:ℝ)*Real.exp 1≤_ at h
            nlinarith only [h]
      have hbad : (∑ j∈J \ K,Real.exp (A j w-w)) ≤ B*Real.exp (-w/2) := by
        have hcard : (((J \ K).card:ℝ))≤(J.card:ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : J \ K⊆J)
        calc
          _ ≤ ∑ _j∈J \ K,Real.exp (-w/2) := by
            apply Finset.sum_le_sum
            intro j hj
            obtain ⟨hjJ,hjK⟩ := Finset.mem_sdiff.mp hj
            have hh : ¬ w/2≤A j w := fun hh => hjK (Finset.mem_filter.mpr ⟨hjJ,hh⟩)
            exact Real.exp_le_exp.mpr (by linarith only [lt_of_not_ge hh])
          _ = ((J \ K).card:ℝ)*Real.exp (-w/2) := by simp [nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hcard.trans hJ) (Real.exp_pos _).le
      linarith only [hsplit,hbad,hag]
  have hFm : Measurable F := by
    unfold F
    exact Finset.measurable_sum _ fun j hj => (hA j hj).sub measurable_id |>.exp
  have hFi : IntegrableOn F (Ioi (0:ℝ)) := by
    apply hGi.mono' hFm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)]
    exact hpoint w hw
  have hsum := setIntegral_mono_on hFi hGi measurableSet_Ioi hpoint
  change _ ≤ _ at hsum
  apply hsum.trans
  unfold G
  rw [integral_add hG0.integrableOn hG1.integrableOn,
    setIntegral_indicator measurableSet_Ioc,setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (show Ioc (0:ℝ) 256⊆Ioi (0:ℝ) from fun _ h => h.1),
    inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤256)),
    integral_add (hm.const_mul _) (hGexp.const_mul _),integral_const_mul,integral_const_mul]
  rw [integral_const_mul B]
  have hC : (∫ _w in Ioc (0:ℝ) 256, Real.exp 1)=256*Real.exp 1 := by
    rw [setIntegral_const,Real.volume_real_Ioc_of_le (by norm_num : (0:ℝ)≤256)]
    norm_num [smul_eq_mul]
  rw [hC]
  have hExpEq : (∫ w in Ioi (256:ℝ), Real.exp (-w/2))=2*Real.exp (-128) := by
    have h := integral_exp_mul_Ioi (a := -1/2) (c := 256) (by norm_num : (-1/2:ℝ)<0)
    have hfun : (fun x : ℝ => Real.exp ((-1/2)*x)) = (fun x => Real.exp (-x/2)) := by
      funext x
      congr 1
      ring
    rw [hfun,show (-1/2:ℝ)*256= -128 by norm_num] at h
    convert h using 1 <;> ring
  rw [hExpEq]
  have he := Real.exp_le_one_iff.mpr (by norm_num : (-128:ℝ)≤0)
  have hh := mul_le_mul_of_nonneg_left hmI (show 0≤256*B*Real.exp 1 by positivity)
  have hh' := mul_le_mul_of_nonneg_left he (show 0≤B*2 by positivity)
  nlinarith only [hh,hh']

#print axioms integrate_many_overlap_losses
end OPN

namespace OPN

theorem harmonic_coprime_insert {a : ℕ} (ha : a.Prime) (R : Finset ℕ) (n : ℕ) :
    (1-(a:ℝ)⁻¹)*(∑ k ∈ (Finset.Icc 1 n).filter (fun k => ∀ p∈R, ¬p∣k), (k:ℝ)⁻¹) ≤
       ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ∀ p∈insert a R, ¬p∣k), (k:ℝ)⁻¹ := by
  classical
  let P := (Finset.Icc 1 n).filter (fun k => ∀ p∈R, ¬p∣k)
  let D := P.filter (fun k => a∣k)
  let G := P.filter (fun k => ¬a∣k)
  let S := (Finset.Icc 1 n).filter (fun k => ∀ p∈insert a R, ¬p∣k)
  have hP : G∪D=P := by
    ext k
    simp only [G,D,Finset.mem_union,Finset.mem_filter]
    tauto
  have hD : Disjoint G D := by
    rw [Finset.disjoint_left]
    intro k hg hd
    exact (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hd).2
  have hS : G=S := by
    ext k
    simp only [G,P,S,Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨⟨hk,hkR⟩,hka⟩
      refine ⟨hk,?_⟩
      rintro p (rfl|hp)
      · exact hka
      · exact hkR p hp
    · rintro ⟨hk,hkR⟩
      exact ⟨⟨hk,fun p hp => hkR p (Or.inr hp)⟩,hkR a (Or.inl rfl)⟩
  let D' := P.filter (fun k => k≤n/a)
  have hsub : (∑ k∈D,(k:ℝ)⁻¹) ≤ (a:ℝ)⁻¹*(∑ k∈P,(k:ℝ)⁻¹) := by
    have he : (∑ k∈D,(k:ℝ)⁻¹) =
        ∑ k∈D.image (fun k => k/a), (a:ℝ)⁻¹*(k:ℝ)⁻¹ := by
      symm
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro k hk
        have hd := (Finset.mem_filter.mp hk).2
        rw [← mul_inv]
        have hcast : (a:ℝ)*((k/a:ℕ):ℝ)=(k:ℝ) := by exact_mod_cast (mul_comm a (k/a)).trans (Nat.div_mul_cancel hd)
        rw [hcast]
      · intro k hk l hl hkl
        have hk' := Nat.div_mul_cancel (Finset.mem_filter.mp hk).2
        have hl' := Nat.div_mul_cancel (Finset.mem_filter.mp hl).2
        change k/a=l/a at hkl
        exact hk'.symm.trans ((congrArg (fun z : ℕ => z*a) hkl).trans hl')
    have hsub : D.image (fun k => k/a) ⊆ P := by
      intro k hk
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hlP,hld⟩ := Finset.mem_filter.mp hl
      obtain ⟨hln,hlR⟩ := Finset.mem_filter.mp hlP
      have hd : l/a*a=l := Nat.div_mul_cancel hld
      have hk1 : 1≤l/a := by
        have hl1 := (Finset.mem_Icc.mp hln).1
        have hne : l/a≠0 := by
          intro hh
          rw [hh,zero_mul] at hd
          exact (Nat.ne_of_gt hl1) hd.symm
        exact Nat.one_le_iff_ne_zero.mpr hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1,(Nat.div_le_self l a).trans (Finset.mem_Icc.mp hln).2⟩,
        fun p hp hd' => hlR p hp (hd ▸ dvd_mul_of_dvd_left hd' a)⟩
    rw [he,Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hsum : (∑ k∈G,(k:ℝ)⁻¹)+(∑ k∈D,(k:ℝ)⁻¹) = ∑ k∈P,(k:ℝ)⁻¹ := by
    rw [← Finset.sum_union hD,hP]
  change _*(∑ k∈P,(k:ℝ)⁻¹) ≤ ∑ k∈S,(k:ℝ)⁻¹
  rw [← hS]
  linarith only [hsum,hsub]

theorem harmonic_coprime_product (R : Finset ℕ) (n : ℕ)
    (hR : ∀ p∈R,p.Prime) :
    (∏ p∈R,(1-(p:ℝ)⁻¹))*(∑ k∈Finset.Icc 1 n,(k:ℝ)⁻¹) ≤
      ∑ k∈(Finset.Icc 1 n).filter (fun k => ∀ p∈R,¬p∣k),(k:ℝ)⁻¹ := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | @insert a R ha ih =>
    have hp := hR a (Finset.mem_insert_self _ _)
    have hh := ih (fun p hp => hR p (Finset.mem_insert_of_mem hp))
    have hpos : 0≤1-(a:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le))
    rw [Finset.prod_insert ha,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hh hpos).trans (harmonic_coprime_insert hp R n)

#print axioms harmonic_coprime_product
end OPN

namespace OPN

/-- The finite product expansion splits choices of local weights.
This is the combinatorial part of the growing-cutoff denominator bound. -/
theorem product_split_lower {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι→ℝ)
    (ha : ∀ i∈s, 0≤a i) (hb : ∀ i∈s, 0≤b i) (L : Finset ι → ℝ)
    (hL : ∀ t⊆s, L t≤1) :
    (∑ t∈s.powerset, L t*(∏ i∈t, b i)*(∏ i∈s\t, a i)) ≤
      ∏ i∈s,(a i+b i) := by
  classical
  rw [show (∏ i∈s,(a i+b i)) = ∏ i∈s,(b i+a i) by
    apply Finset.prod_congr rfl
    intro i _
    rw [add_comm]]
  rw [Finset.prod_add]
  apply Finset.sum_le_sum
  intro t ht
  have ht' := Finset.mem_powerset.mp ht
  have htb : 0≤∏ i∈t,b i := Finset.prod_nonneg fun i hi => hb i (ht' hi)
  have hta : 0≤∏ i∈s\t,a i := Finset.prod_nonneg fun i hi => ha i (Finset.mem_sdiff.mp hi).1
  have hh := mul_le_mul_of_nonneg_right (hL t ht') (mul_nonneg htb hta)
  simpa only [one_mul,mul_assoc] using hh

#print axioms product_split_lower
end OPN

namespace OPN

theorem finite_crossing_contradiction {ι : Type*} {q : ℝ} (s : Finset ℕ)
    (A covered exceptional : ι→ℕ→ℝ)
    (hq : q < 3/4)
    (hdecomp : ∀ t∈s, ∀ i, A i t≤covered i t+exceptional i t)
    (hE : ∀ t∈s, ∀ i, exceptional i t≤q)
    (hCount : ∀ t∈s, (∀ r∈s, r<t → ∀ i, A i r<1) → ∀ i, covered i t≤1/4) :
    ∀ t∈s, ∀ i, A i t<1 := by
  apply no_first_crossing
  intro t ht hprev i
  linarith only [hdecomp t ht i,hE t ht i,hCount t ht hprev i,hq]

theorem growth_from_mass_at_large_prime {s : Finset ℕ} {T c : ℝ}
    (hT : 0<T) (hmin : ∀ p∈s, T≤(p:ℝ))
    (hm : c<∑ p∈s,(p:ℝ)⁻¹) :
    c*T<(s.card:ℝ) := by
  have h : (∑ p∈s,(p:ℝ)⁻¹) ≤ (s.card:ℝ)*T⁻¹ := by
    calc
      _ ≤ ∑ _p∈s,T⁻¹ := Finset.sum_le_sum fun p hp => inv_anti₀ hT (hmin p hp)
      _ = _ := by simp
  exact (lt_div_iff₀ hT).mp (by simpa [div_eq_mul_inv] using hm.trans_le h)

#print axioms finite_crossing_contradiction
#print axioms growth_from_mass_at_large_prime
end OPN
