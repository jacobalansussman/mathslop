import BroadMoment

namespace OPNTable

def upperPrimeTerm (j n : ℕ) : ℕ :=
  if primeFlag n then NewBounds.up (localCount j n*(logs n).2) (n-localCount j n) else 0

theorem upperPrimeTerm_sound {j : ℕ} (hj : j=3 ∨ j=5) (n : ℕ) (hn : n ≤ X)
    (hlogs : logsMatch = true) : (D:ℝ) *
      (if n.Prime then localWeight j n * Real.log (n:ℝ) else 0) ≤ (upperPrimeTerm j n:ℝ) := by
  unfold upperPrimeTerm
  by_cases hp : n.Prime
  · rw [show primeFlag n = true from (primeFlag_iff hn).mpr hp]
    simp only [ite_true,hp]
    have hlt := localCount_lt hj hp
    have hden : 0 < (n-localCount j n:ℕ) := by omega
    have hden' : 0 < (n:ℝ) - (localCount j n:ℝ) := sub_pos.mpr (by exact_mod_cast hlt)
    have hh : localCount j n*(logs n).2 ≤
        NewBounds.up (localCount j n*(logs n).2) (n-localCount j n)*(n-localCount j n) := by
      unfold NewBounds.up
      have hf := Nat.mod_add_div (localCount j n*(logs n).2+(n-localCount j n)-1) (n-localCount j n)
      have hm := Nat.mod_lt (localCount j n*(logs n).2+(n-localCount j n)-1) hden
      rw [Nat.mul_comm ((localCount j n*(logs n).2+(n-localCount j n)-1)/(n-localCount j n))]
      omega
    have hh' : (localCount j n:ℝ)*((logs n).2:ℝ) ≤
        (NewBounds.up (localCount j n*(logs n).2) (n-localCount j n):ℝ)*
          ((n:ℝ)-(localCount j n:ℝ))  := by
      have hcast : ((localCount j n*(logs n).2:ℕ):ℝ) ≤
          ((NewBounds.up (localCount j n*(logs n).2) (n-localCount j n)*(n-localCount j n):ℕ):ℝ) := by
        exact_mod_cast hh
      push_cast [Nat.cast_sub hlt.le] at hcast
      exact hcast
    have hlog := (logsMatch_sound hlogs hp.pos hn).2
    have hm := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (localCount j n))
    have hh'' := (div_le_iff₀ hden').mpr hh'
    unfold localWeight
    apply le_trans _ hh''
    apply (le_div_iff₀ hden').mpr
    convert hm using 1 <;> field_simp [hden'.ne'] <;> ring
  · have hh : primeFlag n = false := Bool.eq_false_iff.mpr (fun h => hp ((primeFlag_iff hn).mp h))
    simp [hh,hp]

def upperPrefix (j : ℕ) : Array ℕ := Id.run do
  let pf := least
  let mut P := Array.replicate (X+1) 0
  let mut acc := 0
  for n in [1:X+1] do
    let f := pf[n]!
    let p := if f == 0 then n else f
    if 1 < n && p == n then
      acc := acc+NewBounds.up (localCount j n*(logs n).2) (n-localCount j n)
    P := P.set! n acc
  return P

def upperPrefixOK (j : ℕ) : Bool :=
  let P := upperPrefix j
  P[0]! == 0 && (List.range X).all (fun n =>
    P[n+1]! == P[n]! + upperPrimeTerm j (n+1))

theorem upperPrefix_sum {j : ℕ} (h : upperPrefixOK j = true) :
    ∀ n ≤ X, (upperPrefix j)[n]! = ∑ p ∈ Finset.Icc 1 n, upperPrimeTerm j p := by
  have hh := Bool.and_eq_true_iff.mp h
  intro n
  induction n with
  | zero => intro _; simpa using hh.1
  | succ n ih =>
    intro hn
    have hstep := List.all_eq_true.mp hh.2 n (List.mem_range.mpr (by omega))
    have hs : (upperPrefix j)[n+1]! = (upperPrefix j)[n]! + upperPrimeTerm j (n+1) :=
      beq_iff_eq.mp hstep
    rw [hs, ih (by omega), Finset.sum_Icc_succ_top]
    omega

theorem upperPrefix_bound {j n : ℕ} (hj : j=3 ∨ j=5) (hn : n ≤ X)
    (h : upperPrefixOK j = true) (hl : logsMatch = true) :
    (D:ℝ) * OPN.upperPrimeWeightLog (localWeight j) n ≤ ((upperPrefix j)[n]! : ℝ) := by
  classical
  rw [upperPrefix_sum h n hn, Nat.cast_sum, OPN.upperPrimeWeightLog, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  simpa only [mul_ite,mul_zero] using upperPrimeTerm_sound hj p ((Finset.mem_Icc.mp hp).2.trans hn) hl

#print axioms upperPrefix_bound
end OPNTable

namespace OPNTable

def upperExcessOK (j : ℕ) : Bool :=
  let P := upperPrefix j
  (List.range (X+1)).all (fun n =>
    if primeFlag n then decide (200*P[n]! ≤ 401*(logs n).1+200*D) else true) &&
  decide (200*P[X]!+ 22*D/10 ≤ 401*(logs X).1+200*D)

def upperAllOK : Bool :=
  upperPrefixOK 3 && upperPrefixOK 5 && upperExcessOK 3 && upperExcessOK 5

theorem upper_table_checked : upperAllOK = true := by native_decide
#print axioms upper_table_checked
end OPNTable

namespace OPNTable

theorem upperInputs {j : ℕ} (hj : j=3 ∨ j=5) :
    upperPrefixOK j = true ∧ upperExcessOK j = true := by
  have h := upper_table_checked
  change (upperPrefixOK 3 && upperPrefixOK 5 && upperExcessOK 3 && upperExcessOK 5) = true at h
  have ⟨h,h4⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h,h3⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  rcases hj with rfl | rfl
  · exact ⟨h1,h3⟩
  · exact ⟨h2,h4⟩

set_option maxRecDepth 4096 in
theorem upper_at_prime {j p : ℕ} (hj : j=3 ∨ j=5) (hp : p.Prime) (hpX : p≤X) :
    OPN.upperPrimeWeightLog (localWeight j) p ≤ (401/200:ℝ)*Real.log (p:ℝ)+1 := by
  have ⟨hc,he⟩ := upperInputs hj
  change ((List.range (X+1)).all (fun n =>
    if primeFlag n then decide (200*(upperPrefix j)[n]! ≤ 401*(logs n).1+200*D) else true) &&
    decide (200*(upperPrefix j)[X]!+22*D/10 ≤ 401*(logs X).1+200*D)) = true at he
  have h := Bool.and_eq_true_iff.mp he
  have hh := List.all_eq_true.mp h.1 p (List.mem_range.mpr (by omega))
  have hflag := (primeFlag_iff hpX).mpr hp
  have ht : 200*(upperPrefix j)[p]! ≤ 401*(logs p).1+200*D := by
    simpa only [hflag,ite_true,decide_eq_true_eq] using hh
  have hh' : (200:ℝ)*((upperPrefix j)[p]!:ℝ) ≤
      401*((logs p).1:ℝ)+200*(D:ℝ) := by exact_mod_cast ht
  have hlog := (logsMatch_sound checked_logs_match hp.pos hpX).1
  have hsum := upperPrefix_bound hj hpX hc checked_logs_match
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<D by norm_num [D])
  have hD : (D:ℝ)=1000000000000000 := by norm_num [D]
  try rw [hD] at hh'
  try rw [hD] at hlog
  try rw [hD] at hsum
  try rw [hD]
  linarith only [hh',hlog,hsum]

set_option maxRecDepth 4096 in
theorem upper_at_cutoff {j : ℕ} (hj : j=3 ∨ j=5) :
    OPN.upperPrimeWeightLog (localWeight j) X ≤ (401/200:ℝ)*Real.log (X:ℝ)+1-11/1000 := by
  have ⟨hc,he⟩ := upperInputs hj
  change ((List.range (X+1)).all (fun n =>
    if primeFlag n then decide (200*(upperPrefix j)[n]! ≤ 401*(logs n).1+200*D) else true) &&
    decide (200*(upperPrefix j)[X]!+22*D/10 ≤ 401*(logs X).1+200*D)) = true at he
  have h := Bool.and_eq_true_iff.mp he
  have ht : 200*(upperPrefix j)[X]!+22*D/10 ≤ 401*(logs X).1+200*D := of_decide_eq_true h.2
  have hh' : (200:ℝ)*((upperPrefix j)[X]!:ℝ)+2200000000000000 ≤
      401*((logs X).1:ℝ)+200*(D:ℝ) := by
    rw [show (22*D/10:ℕ)=2200000000000000 by decide] at ht
    exact_mod_cast ht
  have hlog := (logsMatch_sound checked_logs_match (by norm_num [X]) (le_rfl : X≤X)).1
  have hsum := upperPrefix_bound hj (le_rfl : X≤X) hc checked_logs_match
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<D by norm_num [D])
  have hD : (D:ℝ)=1000000000000000 := by norm_num [D]
  try rw [hD] at hh'
  try rw [hD] at hlog
  try rw [hD] at hsum
  try rw [hD]
  linarith only [hh',hlog,hsum]

theorem upper_finite {j : ℕ} (hj : j=3 ∨ j=5) {t : ℝ} (ht : 1≤t) (htX : t≤X) :
    OPN.upperPrimeWeightLog (localWeight j) ⌊t⌋₊ ≤ (401/200:ℝ)*Real.log t+1 := by
  classical
  let S := (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime
  by_cases h : S.Nonempty
  · let p := S.max' h
    have hp := Finset.mem_filter.mp (S.max'_mem h)
    have hpt : (p:ℝ)≤t := (Nat.le_floor_iff (by linarith : 0≤t)).mp (Finset.mem_Icc.mp hp.1).2
    have hpX : p≤X := by exact_mod_cast hpt.trans htX
    have hsame : (Finset.Icc 1 p).filter Nat.Prime = S := by
      ext r
      simp only [S,Finset.mem_filter,Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1,h2⟩,hr⟩
        exact ⟨⟨h1,h2.trans (Finset.mem_Icc.mp hp.1).2⟩,hr⟩
      · intro hr
        exact ⟨⟨hr.1.1,S.le_max' _ (by simpa only [S,Finset.mem_filter,Finset.mem_Icc] using hr)⟩,hr.2⟩
    have hh := upper_at_prime hj hp.2 hpX
    unfold OPN.upperPrimeWeightLog at *
    rw [hsame] at hh
    have hlog := Real.log_le_log (show (0:ℝ)<p by exact_mod_cast hp.2.pos) hpt
    linarith only [hh,hlog]
  · have hs : S=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    unfold OPN.upperPrimeWeightLog
    change (∑ p ∈ S, _) ≤ _
    rw [hs,Finset.sum_empty]
    linarith [Real.log_nonneg ht]

#print axioms upper_finite
#print axioms upper_at_cutoff
end OPNTable

namespace OPNTable

theorem upper_increment {j : ℕ} (hj : j=3 ∨ j=5) {t : ℝ} (ht : (X:ℝ) ≤ t) :
    OPN.upperPrimeWeightLog (localWeight j) ⌊t⌋₊ -
      OPN.primeWeightLog (localWeight j) ⌊t⌋₊ -
      (OPN.upperPrimeWeightLog (localWeight j) X -
        OPN.primeWeightLog (localWeight j) X) ≤
      ∑ n ∈ Finset.Ioc X ⌊t⌋₊, 50*Real.log (n:ℝ)/(n:ℝ)^2 := by
  classical
  have ht0 : 0 ≤ t := (by norm_num [X] : (0:ℝ) ≤ X).trans ht
  have hX : X≤⌊t⌋₊ := (Nat.le_floor_iff ht0).mpr ht
  let f := fun n : ℕ => if n.Prime then
    (localWeight j n - (localCount j n:ℝ)/(n:ℝ))*Real.log (n:ℝ) else 0
  have he (q : ℕ) : OPN.upperPrimeWeightLog (localWeight j) q -
      OPN.primeWeightLog (localWeight j) q = ∑ n ∈ Finset.Icc 1 q, f n := by
    have hq := primeWeight_as_rho hj q
    change OPN.primeWeightLog (localWeight j) q = _ at hq
    rw [OPN.upperPrimeWeightLog, hq, ← Finset.sum_sub_distrib,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    unfold f
    split_ifs <;> ring
  have hunion : Finset.Icc 1 X ∪ Finset.Ioc X ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ := by
    ext x
    simp only [Finset.mem_union,Finset.mem_Icc,Finset.mem_Ioc]
    have hx : 1≤X := by norm_num [X]
    omega
  have hdis : Disjoint (Finset.Icc 1 X) (Finset.Ioc X ⌊t⌋₊) := by
    rw [Finset.disjoint_left]
    intro _ h1 h2
    exact ((Finset.mem_Ioc.mp h2).1.not_ge) (Finset.mem_Icc.mp h1).2
  rw [he,he,← hunion,Finset.sum_union hdis,add_sub_cancel_left]
  apply Finset.sum_le_sum
  intro p hp
  have hpX : X < p := (Finset.mem_Ioc.mp hp).1
  have hp10 : (10:ℝ)≤p := by exact_mod_cast (by norm_num [X] at hpX ⊢; omega : 10≤p)
  have hp0 : (0:ℝ)<p := by linarith
  have hl : 0 ≤ Real.log (p:ℝ) := by exact Real.log_nonneg (by linarith)
  unfold f localWeight
  split_ifs with hprime
  · have hr : (localCount j p:ℝ)≤5 := by
      have hnat : localCount j p ≤ 5 := by
        rcases hj with rfl | rfl <;> unfold localCount <;> split_ifs <;> omega
      exact_mod_cast hnat
    have hr0 : 0 ≤ (localCount j p:ℝ) := Nat.cast_nonneg _
    have hden : 0 < (p:ℝ)-localCount j p := by linarith
    have hrd : (localCount j p:ℝ)^2 ≤ 25 := by nlinarith
    have haux : (localCount j p:ℝ)/((p:ℝ)-localCount j p)-(localCount j p:ℝ)/p ≤ 50/(p:ℝ)^2 := by
      have he : (localCount j p:ℝ)/((p:ℝ)-localCount j p)-(localCount j p:ℝ)/p =
          (localCount j p:ℝ)^2/((p:ℝ)*((p:ℝ)-localCount j p)) := by
        field_simp [hp0.ne',hden.ne']
        ring
      rw [he]
      apply (div_le_div_iff₀ (mul_pos hp0 hden) (sq_pos_of_pos hp0)).mpr
      have hsmall := mul_le_mul_of_nonneg_right hrd (show 0 ≤ (p:ℝ)^2 by positivity)
      have hbig := mul_nonneg (show 0 ≤ (p:ℝ) by positivity) (show 0 ≤ 25*(p:ℝ)-50*localCount j p by linarith)
      nlinarith only [hsmall,hbig]
    calc
      _ ≤ (50/(p:ℝ)^2)*Real.log (p:ℝ) := mul_le_mul_of_nonneg_right haux hl
      _ = _ := by ring
  · positivity

#print axioms upper_increment
end OPNTable
