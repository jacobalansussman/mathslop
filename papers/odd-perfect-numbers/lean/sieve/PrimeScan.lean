import MantissaProof
import FactorProof

namespace OPNTable

def primeFlag (n : ℕ) : Bool := 1 < n && factorAt n == n

theorem primeFlag_iff {n : ℕ} (hX : n ≤ X) :
    primeFlag n = true ↔ n.Prime := by
  constructor
  · intro h
    have hh := Bool.and_eq_true_iff.mp h
    have h1 : 1 < n := by simpa using hh.1
    have he : factorAt n = n := by simpa using hh.2
    exact he ▸ (factorAt_prime_dvd h1 hX).1
  · intro hn
    have hp := factorAt_prime_dvd hn.one_lt hX
    have he := (Nat.dvd_prime hn).mp hp.2
    have he' : factorAt n = n := he.resolve_left hp.1.ne_one
    simp [primeFlag,hn.one_lt,he']

#print axioms primeFlag_iff
end OPNTable

namespace OPNTable
def lowerPrimeTerm (j n : ℕ) : ℕ :=
  if primeFlag n then localCount j n*(logs n).1/n else 0

theorem lowerPrimeTerm_sound (j n : ℕ) (hn : n ≤ X)
    (hlogs : logsMatch = true) :
    (lowerPrimeTerm j n:ℝ) ≤ (D:ℝ) *
      (if n.Prime then (localCount j n:ℝ)/(n:ℝ)*Real.log (n:ℝ) else 0) := by
  unfold lowerPrimeTerm
  by_cases hp : n.Prime
  · rw [show primeFlag n = true from (primeFlag_iff hn).mpr hp]
    simp only [ite_true,hp]
    have hlog := (logsMatch_sound hlogs hp.pos hn).1
    have hdiv : (0:ℝ) < n := by exact_mod_cast hp.pos
    have hnum : ((localCount j n*(logs n).1/n:ℕ):ℝ)*(n:ℝ) ≤
      (localCount j n:ℝ)*((logs n).1:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (localCount j n*(logs n).1) n
    have hq := (le_div_iff₀ hdiv).mpr hnum
    have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (localCount j n))
    refine hq.trans ((div_le_div_of_nonneg_right hmul hdiv.le).trans ?_)
    apply le_of_eq
    ring
  · have hh : primeFlag n = false := Bool.eq_false_iff.mpr (fun h => hp ((primeFlag_iff hn).mp h))
    simp [hh,hp]

#print axioms lowerPrimeTerm_sound
end OPNTable

namespace OPNTable
def primePrefix (j : ℕ) : Array ℕ := Id.run do
  let pf := least
  let mut P := Array.replicate (X+1) 0
  let mut acc := 0
  for n in [1:X+1] do
    let f := pf[n]!
    let p := if f == 0 then n else f
    if 1 < n && p == n then
      acc := acc+localCount j n*(logs n).1/n
    P := P.set! n acc
  return P

def primePrefixOK (j : ℕ) : Bool :=
  let P := primePrefix j
  P[0]! == 0 && (List.range X).all (fun n =>
    P[n+1]! == P[n]! + lowerPrimeTerm j (n+1))

theorem primePrefix_sum {j : ℕ} (h : primePrefixOK j = true) :
    ∀ n ≤ X, (primePrefix j)[n]! = ∑ p ∈ Finset.Icc 1 n, lowerPrimeTerm j p := by
  have hh := Bool.and_eq_true_iff.mp h
  intro n
  induction n with
  | zero => intro _; simpa using hh.1
  | succ n ih =>
    intro hn
    have hstep := List.all_eq_true.mp hh.2 n (List.mem_range.mpr (by omega))
    have hs : (primePrefix j)[n+1]! = (primePrefix j)[n]! + lowerPrimeTerm j (n+1) :=
      beq_iff_eq.mp hstep
    rw [hs, ih (by omega), Finset.sum_Icc_succ_top]
    omega

theorem primePrefix_bound {j n : ℕ} (hn : n ≤ X)
    (h : primePrefixOK j = true) (hl : logsMatch = true) :
    ((primePrefix j)[n]! : ℝ) ≤ (D:ℝ) *
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (localCount j p:ℝ)/p*Real.log (p:ℝ) := by
  classical
  rw [primePrefix_sum h n hn, Nat.cast_sum, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  exact lowerPrimeTerm_sound j p ((Finset.mem_Icc.mp hp).2.trans hn) hl

#print axioms primePrefix_bound
end OPNTable

namespace OPNTable
def gapOK (j : ℕ) : Bool :=
  let P := primePrefix j
  let b := if j=3 then 3283 else 3520
  (List.range X).all (fun n =>
    let k := n+1
    if primeFlag k then
      decide (399*(logs k).2 ≤ 200*P[n]! + 200*D*b/1000)
    else true) &&
  decide (399*(logs X).2+2*D ≤ 200*P[X]! + 200*D*b/1000)

set_option maxRecDepth 4096 in
theorem gap_endpoint_sound {j : ℕ} (h : gapOK j = true)
    (hc : primePrefixOK j = true) (hl : logsMatch = true) :
    (399/200:ℝ)*Real.log (X:ℝ) - (if j=3 then 3283/1000 else 3520/1000) + 1/100
      ≤ ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (localCount j p:ℝ)/p*Real.log (p:ℝ) := by
  unfold gapOK at h
  dsimp only at h
  have hh := Bool.and_eq_true_iff.mp h
  have hs := primePrefix_bound (j := j) (n := X) le_rfl hc hl
  have hx := (logsMatch_sound hl (n := X) (by norm_num [X]) le_rfl).2
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < D by norm_num [D])
  have hh' : 399*(logs X).2+2*D ≤
      200*(primePrefix j)[X]! + 200*D*(if j=3 then 3283 else 3520)/1000 :=
    of_decide_eq_true hh.2
  by_cases hj : j=3
  · rw [if_pos hj] at hh' ⊢
    have hh'' : (399:ℝ)*(logs X).2+2*(D:ℝ) ≤
        200*((primePrefix j)[X]! : ℝ) + 656600000000000000 := by
      have hd : (200*D*3283/1000:ℕ) = 656600000000000000 := by decide
      rw [hd] at hh'
      exact_mod_cast hh'
    have hD : (D:ℝ) = 1000000000000000 := by norm_num [D]
    try rw [hD] at hx
    try rw [hD] at hh''
    try rw [hD] at hs
    try rw [hD]
    linarith only [hx,hs,hh'']
  · rw [if_neg hj] at hh' ⊢
    have hh'' : (399:ℝ)*(logs X).2+2*(D:ℝ) ≤
        200*((primePrefix j)[X]! : ℝ) + 704000000000000000 := by
      have hd : (200*D*3520/1000:ℕ) = 704000000000000000 := by decide
      rw [hd] at hh'
      exact_mod_cast hh'
    have hD : (D:ℝ) = 1000000000000000 := by norm_num [D]
    try rw [hD] at hx
    try rw [hD] at hh''
    try rw [hD] at hs
    try rw [hD]
    linarith only [hx,hs,hh'']

#print axioms gap_endpoint_sound
end OPNTable

namespace OPNTable
theorem prime_sum_constant_to_edge (j : ℕ) {n k : ℕ} (hnk : n < k)
    (hgap : ∀ p : ℕ, n < p → p < k → ¬p.Prime) :
    ((Finset.Icc 1 n).filter Nat.Prime) = ((Finset.Ico 1 k).filter Nat.Prime) := by
  classical
  ext p
  simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ico]
  constructor
  · rintro ⟨⟨ha,hb⟩,hp⟩
    exact ⟨⟨ha,hb.trans_lt hnk⟩,hp⟩
  · rintro ⟨⟨ha,hb⟩,hp⟩
    refine ⟨⟨ha,?_⟩,hp⟩
    by_contra! hh
    exact hgap p hh hb hp

#print axioms prime_sum_constant_to_edge
end OPNTable

namespace OPNTable
theorem coeff_rewrite {j p : ℕ} (hj : j=3 ∨ j=5) (hp : p.Prime) :
    let a := (localCount j p:ℝ)/((p:ℝ)-(localCount j p:ℝ))
    a/(1+a) = (localCount j p:ℝ)/(p:ℝ) := by
  intro a
  have hr : (localCount j p:ℝ) < (p:ℝ) := by exact_mod_cast localCount_lt hj hp
  have hh : 0 < (p:ℝ)-(localCount j p:ℝ) := sub_pos.mpr hr
  have hP : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hh.le
  have h1 : 1+a ≠ 0 := by linarith
  apply (div_eq_div_iff h1 hP.ne').mpr
  dsimp [a]
  field_simp [hh.ne']
  <;> ring

theorem primeWeight_as_rho {j : ℕ} (hj : j=3 ∨ j=5) (n : ℕ) :
    OPN.primeWeightLog (fun p => (localCount j p:ℝ)/((p:ℝ)-(localCount j p:ℝ))) n =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (localCount j p:ℝ)/p*Real.log (p:ℝ) := by
  unfold OPN.primeWeightLog
  apply Finset.sum_congr rfl
  intro p hp
  rw [coeff_rewrite hj (Finset.mem_filter.mp hp).2]

#print axioms primeWeight_as_rho
end OPNTable

namespace OPNTable
def allGapOK (j : ℕ) : Bool :=
  let P := primePrefix j
  let b := if j=3 then 3283 else 3520
  (List.range X).all (fun n =>
    if 1 ≤ n then decide (399*(logs (n+1)).2 ≤ 200*P[n]!+200*D*b/1000) else true)

theorem allGap_sound (j : ℕ) (h : allGapOK j = true)
    (hc : primePrefixOK j = true) (hl : logsMatch = true)
    (n : ℕ) (hn : 1 ≤ n) (hnX : n < X) :
    (399/200:ℝ)*Real.log ((n:ℝ)+1) - (if j=3 then 3283/1000 else 3520/1000)
      ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (localCount j p:ℝ)/p*Real.log (p:ℝ) := by
  have hh := List.all_eq_true.mp h n (List.mem_range.mpr hnX)
  have hh' : 399*(logs (n+1)).2 ≤
      200*(primePrefix j)[n]!+200*D*(if j=3 then 3283 else 3520)/1000 := by
    simpa [hn] using hh
  have hs := primePrefix_bound (j := j) hnX.le hc hl
  have hx := (logsMatch_sound hl (n := n+1) (by omega) (by omega)).2
  rw [Nat.cast_add,Nat.cast_one] at hx
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < D by norm_num [D])
  by_cases hj : j=3
  · rw [if_pos hj] at hh' ⊢
    have hb : (200*D*3283/1000:ℕ) = 656600000000000000 := by decide
    rw [hb] at hh'
    have hh'' : (399:ℝ)*(logs (n+1)).2 ≤
        200*((primePrefix j)[n]! : ℝ) + 656600000000000000 := by exact_mod_cast hh'
    norm_num [D] at hx hs ⊢
    linarith only [hx,hs,hh'']
  · rw [if_neg hj] at hh' ⊢
    have hb : (200*D*3520/1000:ℕ) = 704000000000000000 := by decide
    rw [hb] at hh'
    have hh'' : (399:ℝ)*(logs (n+1)).2 ≤
        200*((primePrefix j)[n]! : ℝ) + 704000000000000000 := by exact_mod_cast hh'
    norm_num [D] at hx hs ⊢
    linarith only [hx,hs,hh'']

#print axioms allGap_sound
end OPNTable

namespace OPNTable
theorem weightedPrime_cutoff {j : ℕ} (h : allGapOK j = true)
    (he : gapOK j = true) (hc : primePrefixOK j = true) (hl : logsMatch = true)
    {x : ℝ} (hx : 1 ≤ x) (hX : x ≤ X) :
    (399/200:ℝ)*Real.log x-(if j=3 then 3283/1000 else 3520/1000) ≤
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (localCount j p:ℝ)/p*Real.log (p:ℝ) := by
  refine OPN.finite_cutoff_from_gap (X := X)
    (B := fun n => ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (localCount j p:ℝ)/p*Real.log (p:ℝ))
    (d := 399/200) (b := if j=3 then 3283/1000 else 3520/1000) (by norm_num) ?_ ?_ hx hX
  · exact allGap_sound j h hc hl
  · have hh := gap_endpoint_sound he hc hl
    linarith only [hh]

#print axioms weightedPrime_cutoff
end OPNTable

namespace OPNTable
def allPrimeScansOK : Bool :=
  primePrefixOK 3 && primePrefixOK 5 && allGapOK 3 && allGapOK 5 && gapOK 3 && gapOK 5

theorem checked_prime_scans : allPrimeScansOK = true := by native_decide
#print axioms checked_prime_scans
end OPNTable

namespace OPNTable
theorem scannedInputs {j : ℕ} (hj : j=3 ∨ j=5) :
    primePrefixOK j = true ∧ allGapOK j = true ∧ gapOK j = true := by
  have h := checked_prime_scans
  change (primePrefixOK 3 && primePrefixOK 5 && allGapOK 3 && allGapOK 5 &&
    gapOK 3 && gapOK 5) = true at h
  obtain ⟨h, h6⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h5⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  rcases hj with rfl | rfl
  · exact ⟨h1,h3,h5⟩
  · exact ⟨h2,h4,h6⟩

theorem verified_finite_prime_inputs {j : ℕ} (hj : j=3 ∨ j=5) :
    (∀ x : ℝ, 1 ≤ x → x ≤ X → (399/200:ℝ)*Real.log x-
      (if j=3 then 3283/1000 else 3520/1000) ≤
      OPN.primeWeightLog (fun p => (localCount j p:ℝ)/((p:ℝ)-(localCount j p:ℝ))) ⌊x⌋₊) ∧
    ((399/200:ℝ)*Real.log (X:ℝ) - (if j=3 then 3283/1000 else 3520/1000)+1/100 ≤
      OPN.primeWeightLog (fun p => (localCount j p:ℝ)/((p:ℝ)-(localCount j p:ℝ))) X) := by
  have ⟨hp,hg,he⟩ := scannedInputs hj
  constructor
  · intro x hx hX
    rw [primeWeight_as_rho hj]
    exact weightedPrime_cutoff hg he hp checked_logs_match hx hX
  · rw [primeWeight_as_rho hj]
    exact gap_endpoint_sound he hp checked_logs_match

#print axioms verified_finite_prime_inputs
end OPNTable
