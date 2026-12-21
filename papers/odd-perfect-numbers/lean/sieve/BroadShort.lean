import BroadGlobal

namespace OPNTable

def shortWeight (j : ℕ) : Array ℕ := Id.run do
  let mut a := (Array.replicate 3001 0).set! 1 D
  for n in [2:3001] do
    let p := factorAt n
    let m := n/p
    let r := localCount j p
    a := a.set! n (if p ∣ m then 0 else NewBounds.up (r*a[m]!) (p-r))
  return a

def shortPrefix (j : ℕ) : Array ℕ := Id.run do
  let w := shortWeight j
  let mut a := Array.replicate 3001 0
  let mut t := 0
  for n in [1:3001] do
    t := t+w[n]!
    a := a.set! n t
  return a

def shortShift (j n : ℕ) : ℕ :=
  (logs n).1 * 1000 / D + NewBounds.b j + 4000

def shortCoeff (j : ℕ) : ℕ := if j=3 then 310 else 183

def shortCertificate (j : ℕ) : Bool :=
  let W := shortWeight j
  let P := shortPrefix j
  decide (D ≤ W[1]! ∧ P[0]! = 0) &&
  (List.range 3000).all (fun n =>
    let k := n+1
    let p := factorAt k
    let m := k/p
    let r := localCount j p
    (if 1<k then decide (W[k]! = (if p ∣ m then 0 else NewBounds.up (r*W[m]!) (p-r))) else true) &&
    decide (P[k]! = P[n]! + W[k]!) &&
    decide ((1000*P[k]!)^200*1000^399 ≤ (D*shortCoeff j)^200*(shortShift j k)^399))

theorem short_certificate_checked : shortCertificate 3 = true ∧ shortCertificate 5 = true := by
  native_decide

theorem up_mul_ge (a b : ℕ) (hb : 0<b) : a ≤ NewBounds.up a b * b := by
  unfold NewBounds.up
  have hf := Nat.mod_add_div (a+b-1) b
  have hm := Nat.mod_lt (a+b-1) hb
  rw [Nat.mul_comm ((a+b-1)/b)]
  omega

theorem short_weight_upper {j : ℕ} (hj : j=3 ∨ j=5) (hh : shortCertificate j = true)
    (n : ℕ) (hn : 0<n) (hn' : n≤3000) :
    (D:ℝ)*OPN.squarefreeWeight (localWeight j) n ≤ ((shortWeight j)[n]!:ℝ) := by
  have h := Bool.and_eq_true_iff.mp hh
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n=1
    · subst n
      have h1 : D ≤ (shortWeight j)[1]! := (of_decide_eq_true h.1).1
      simp [OPN.squarefreeWeight]
      exact_mod_cast h1
    have hN : 1<n := by omega
    let p := factorAt n
    let m := n/p
    let r := localCount j p
    have ⟨hprime,hdiv⟩ := factorAt_prime_dvd hN (by norm_num [X]; omega)
    have hmul : p*m=n := by rw [mul_comm]; exact Nat.div_mul_cancel hdiv
    have hm : 0<m := by
      by_contra h
      have hz : m=0 := Nat.eq_zero_of_not_pos h
      have hh : n=0 := by simpa only [hz,mul_zero] using hmul.symm
      exact hn.ne' hh
    have hmlt : m<n := Nat.div_lt_self hn hprime.one_lt
    have hr : r<p := localCount_lt hj hprime
    have hden : 0<(p:ℝ)-(r:ℝ) := sub_pos.mpr (by exact_mod_cast hr)
    have hstep := List.all_eq_true.mp h.2 (n-1) (List.mem_range.mpr (by omega))
    have he : n-1+1=n := by omega
    dsimp only at hstep
    rw [he] at hstep
    have hw : (shortWeight j)[n]! = if p ∣ m then 0
        else NewBounds.up (r*(shortWeight j)[m]!) (p-r) := by
      have hstep := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hstep).1).1
      rw [if_pos hN] at hstep
      exact of_decide_eq_true hstep
    by_cases hs : Squarefree n
    · have he' : ¬p ∣ m := by
        have hh := Nat.coprime_of_squarefree_mul (show Squarefree (p*m) from hmul.symm ▸ hs)
        exact hprime.coprime_iff_not_dvd.mp hh
      have hsm : Squarefree m := (Nat.squarefree_mul (hprime.coprime_iff_not_dvd.mpr he')).mp
        (hmul.symm ▸ hs) |>.2
      have hh' := ih m hmlt hm (by omega)
      have hW := OPN.squarefreeWeight_mul_prime (localWeight j) hprime hsm he'
      rw [hmul] at hW
      rw [hW,hw,if_neg he']
      have hround := up_mul_ge (r*(shortWeight j)[m]!) (p-r) (by omega)
      have hhcast : ((r*(shortWeight j)[m]!:ℕ):ℝ) ≤
          ((NewBounds.up (r*(shortWeight j)[m]!) (p-r)*(p-r):ℕ):ℝ) := by exact_mod_cast hround
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hr.le] at hhcast
      have hR := (div_le_iff₀ hden).mpr hhcast
      apply le_trans _ hR
      have hh'' := mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg r : (0:ℝ)≤r)
      unfold localWeight
      apply (le_div_iff₀ hden).mpr
      change (D:ℝ)*((r:ℝ)/((p:ℝ)-r)*OPN.squarefreeWeight (localWeight j) m)*
        ((p:ℝ)-r) ≤ (r:ℝ)*(shortWeight j)[m]!
      convert hh'' using 1 <;> field_simp [hden.ne'] <;> ring
    · simp [OPN.squarefreeWeight,hs]

#print axioms short_weight_upper
end OPNTable

namespace OPNTable

theorem short_prefix_eq {j : ℕ} (hh : shortCertificate j = true) (n : ℕ) (hn : n≤3000) :
    (shortPrefix j)[n]! = ∑ k ∈ Finset.Icc 1 n, (shortWeight j)[k]! := by
  have h := Bool.and_eq_true_iff.mp hh
  induction n with
  | zero =>
    have hz : (shortPrefix j)[0]! = 0 := (of_decide_eq_true h.1).2
    simpa using hz
  | succ n ih =>
    have hstep := List.all_eq_true.mp h.2 n (List.mem_range.mpr (by omega))
    have hstep := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hstep).1).2
    have he : (shortPrefix j)[n+1]! = (shortPrefix j)[n]!+(shortWeight j)[n+1]! := of_decide_eq_true hstep
    rw [he, ih (by omega),Finset.sum_Icc_succ_top]
    omega

set_option maxRecDepth 4096 in
theorem short_sieve_upper {j : ℕ} (hj : j=3∨j=5) {n : ℕ} (hn : 0<n) (hn' : n≤3000) :
    OPN.sieveSum (localWeight j) n ≤ (shortCoeff j:ℝ)/1000*
      (Real.log (n:ℝ)+shift j+4)^(399/200:ℝ) := by
  classical
  have hh : shortCertificate j = true := by
    rcases hj with rfl | rfl
    · exact short_certificate_checked.1
    · exact short_certificate_checked.2
  have h := Bool.and_eq_true_iff.mp hh
  have hstep := List.all_eq_true.mp h.2 (n-1) (List.mem_range.mpr (by omega))
  have he : n-1+1=n := by omega
  dsimp only at hstep
  rw [he] at hstep
  have hp : (1000*(shortPrefix j)[n]!)^200*1000^399 ≤
      (D*shortCoeff j)^200*(shortShift j n)^399 := of_decide_eq_true (Bool.and_eq_true_iff.mp hstep).2
  have hreal : (1000*(shortPrefix j)[n]!:ℝ)^200*(1000:ℝ)^399 ≤
      ((D:ℝ)*shortCoeff j)^200*(shortShift j n:ℝ)^399 := by exact_mod_cast hp
  have hD : 0<(D:ℝ) := by norm_num [D]
  have hsum : (D:ℝ)*OPN.sieveSum (localWeight j) n ≤ (shortPrefix j)[n]! := by
    rw [OPN.sieveSum,Finset.mul_sum,short_prefix_eq hh n hn',Nat.cast_sum]
    apply le_trans (Finset.sum_le_sum fun k hk =>
      short_weight_upper hj hh k (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        ((Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2.trans hn'))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  have hpref : ((shortPrefix j)[n]!:ℝ)/D ≤ (shortCoeff j:ℝ)/1000*
      ((shortShift j n:ℝ)/1000)^(399/200:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (200:ℕ) ≠ 0)).mp
    rw [mul_pow, div_pow,div_pow,← Real.rpow_natCast (_ ^ (_:ℝ)) 200,
      ← Real.rpow_mul (by positivity)]
    rw [show ((399/200:ℝ)*(200:ℕ))=((399:ℕ):ℝ) by norm_num,Real.rpow_natCast,div_pow]
    change ((shortPrefix j)[n]!:ℝ)^200/(D:ℝ)^200 ≤
      ((shortCoeff j:ℝ)^200/(1000:ℝ)^200)*((shortShift j n:ℝ)^399/(1000:ℝ)^399)
    have hd2 : 0 < (D:ℝ)^200 := pow_pos hD _
    have h1000 : 0 < (1000:ℝ)^200*(1000:ℝ)^399 := by positivity
    rw [div_mul_div_comm]
    apply (div_le_div_iff₀ hd2 h1000).mpr
    simpa only [mul_pow,mul_comm,mul_left_comm,mul_assoc] using hreal
  have harg : (shortShift j n:ℝ)/1000 ≤ Real.log (n:ℝ)+shift j+4 := by
    unfold shortShift
    push_cast
    have hnat := Nat.div_mul_le_self ((logs n).1 * 1000) D
    have hh : (((logs n).1*1000/D:ℕ):ℝ)*(D:ℝ) ≤ ((logs n).1:ℝ)*1000 := by exact_mod_cast hnat
    have ht := (le_div_iff₀ hD).mpr hh
    have hnX : n≤X := by norm_num [X]; omega
    have hlog := (logsMatch_sound checked_logs_match hn hnX).1
    have hlog' := (div_le_iff₀ hD).mpr (mul_comm (D:ℝ) (Real.log (n:ℝ)) ▸ hlog)
    have hScaled : (((logs n).1 * 1000 / D : ℕ):ℝ) ≤ Real.log (n:ℝ)*1000 := by
      apply ht.trans
      have hm := mul_le_mul_of_nonneg_right hlog' (show (0:ℝ)≤1000 by norm_num)
      convert hm using 1 <;> ring
    rcases hj with rfl | rfl <;> norm_num [NewBounds.b,shift] <;> linarith only [hScaled]
  have hmono := Real.rpow_le_rpow (show (0:ℝ)≤(shortShift j n:ℝ)/1000 by positivity) harg
    (by norm_num : (0:ℝ)≤399/200)
  exact ((le_div_iff₀ hD).mpr (by simpa only [mul_comm] using hsum)).trans
    (hpref.trans (mul_le_mul_of_nonneg_left hmono (by positivity)))

#print axioms short_sieve_upper
end OPNTable

namespace OPNTable

theorem exp_eight_lt : Real.exp 8 < (3000:ℝ) := by
  have h := (logsMatch_sound checked_logs_match (n := 3000) (by decide) (by decide)).1
  have hval : 8000000000000000 < (logs 3000).1 := by native_decide
  have hv : (8000000000000000:ℝ) < ((logs 3000).1:ℝ) := by exact_mod_cast hval
  have hd : (D:ℝ)=1000000000000000 := by norm_num [D]
  rw [hd] at h
  have hh : 8<Real.log (3000:ℝ) := by
    change 1000000000000000 * Real.log (3000:ℝ) ≥ ((logs 3000).1:ℝ) at h
    linarith only [h,hv]
  rwa [← Real.exp_lt_exp,Real.exp_log (by norm_num : (0:ℝ)<3000)] at hh

theorem ratio_actual_all (hRR : RRBounds) {j : ℕ} (hj : j=3∨j=5)
    {w v : ℝ} (hw : 0≤w) (hwv : w≤v) (hv : Real.log (X:ℝ)≤v) :
    OPN.sieveSum (localWeight j) ⌊Real.exp w⌋₊/OPN.sieveSum (localWeight j) ⌊Real.exp v⌋₊ ≤
      (1004/1000:ℝ)*((w+shift j+4)/(v+shift j))^(399/200:ℝ) := by
  by_cases h : 8≤w
  · exact ratio_shifted_large hRR hj h hwv hv
  have h₁ : 0<⌊Real.exp w⌋₊ := by
    have h := (Nat.le_floor_iff (Real.exp_pos w).le).mpr (show (1:ℝ)≤Real.exp w from Real.one_le_exp hw)
    exact h
  have h₂ : ⌊Real.exp w⌋₊≤3000 := by
    have he := (Real.exp_le_exp.mpr (le_of_not_ge h)).trans exp_eight_lt.le
    have hh := (Nat.floor_le (Real.exp_pos w).le).trans he
    exact_mod_cast hh
  have h₃ := short_sieve_upper hj h₁ h₂
  have h₄ : Real.log (⌊Real.exp w⌋₊:ℝ) ≤ w := by
    have hf := Nat.floor_le (Real.exp_pos w).le
    have hlog := Real.log_le_log (by exact_mod_cast h₁) hf
    simpa only [Real.log_exp] using hlog
  let c : ℝ := if j=3 then 311/1000 else 18357/100000
  have hsmall : (shortCoeff j:ℝ)/1000 ≤ c := by rcases hj with rfl | rfl <;> norm_num [shortCoeff,c]
  have hc : 0<c := by rcases hj with rfl | rfl <;> norm_num [c]
  have hb : 0<shift j := by rcases hj with rfl | rfl <;> norm_num [shift]
  have hp := Real.rpow_le_rpow
    (show 0≤Real.log (⌊Real.exp w⌋₊:ℝ)+shift j+4 by
      have hlog := Real.log_nonneg (by exact_mod_cast h₁ : (1:ℝ)≤⌊Real.exp w⌋₊)
      linarith)
    (show Real.log (⌊Real.exp w⌋₊:ℝ)+shift j+4 ≤ w+shift j+4 by linarith)
    (by norm_num : (0:ℝ)≤399/200)
  have h₅ := h₃.trans (mul_le_mul hsmall hp (by positivity) hc.le)
  have h₆ := restricted_denominator_from_theta hj
    (fun t ht => (theta_from_RR hRR hj ht).1) (theta_from_RR hRR hj le_rfl).2 hv
  have hvp : 0<v+shift j := by linarith
  have hwp : 0<w+shift j+4 := by linarith
  have hcp := mul_pos hc (Real.rpow_pos_of_pos hvp (399/200:ℝ))
  have h₇ := div_le_div₀ (by positivity : 0≤c*(w+shift j+4)^(399/200:ℝ)) h₅ hcp h₆
  rw [mul_div_mul_left _ _ hc.ne',← Real.div_rpow hwp.le hvp.le] at h₇
  exact h₇.trans (by
    have h0 : 0≤((w+shift j+4)/(v+shift j))^(399/200:ℝ) := by positivity
    nlinarith only [h0])

#print axioms ratio_actual_all
end OPNTable
