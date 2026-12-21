import RootExceptions
import ConditionalSieve

namespace OPN

def rootSum (j p : ℕ) : ℕ := ∑ k ∈ Finset.range j, p^k

def badAt (j q r p : ℕ) : Prop :=
  r ∣ p ∨ (r ≠ q ∧ r ∣ rootSum j p)

noncomputable def restrictedPrimes (N q j : ℕ) (t : ℝ) : Finset ℕ := by
  classical
  exact N.primeFactors.filter (fun p => p ≠ q ∧ N.factorization p = j-1 ∧ (p:ℝ) < t)

theorem restricted_count_split {N q j u : ℕ} {t : ℝ}
    (hN : N ≠ 0) (hperf : ArithmeticFunction.sigma 1 N = 2*N)
    (he : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = 2 ∨ N.factorization p = 4)
    (hodd : ¬ 2 ∣ N)
    (hj : j=3 ∨ j=5) :
    ((restrictedPrimes N q j t).card : ℝ) ≤ 5*u +
      ((by
        classical
        exact (restrictedPrimes N q j t).filter (fun p =>
          ∀ r : ℕ, r.Prime → r ≤ u → ¬ badAt j q r p) : Finset ℕ).card : ℝ) := by
  classical
  let R := (Finset.Icc 1 u).filter (fun r => r.Prime ∧ r ≠ 2 ∧ r ≠ q)
  let Z := Finset.Icc 1 u
  let good := (restrictedPrimes N q j t).filter (fun p =>
    ∀ r : ℕ, r.Prime → r ≤ u → ¬ badAt j q r p)
  let exceptions := Z ∪ (R.biUnion fun r => N.primeFactors.filter (fun p =>
    r ∣ ∑ k ∈ Finset.range (N.factorization p+1), p^k))
  have hE : exceptions.card ≤ 5*u := restricted_total_exceptions hN hperf he R Z
    (Finset.filter_subset _ _) (fun _ h => h) (fun _ h => (Finset.mem_filter.mp h).2)
  have hc : restrictedPrimes N q j t ⊆ exceptions ∪ good := by
    intro p hp
    by_cases hg : p ∈ good
    · exact Finset.mem_union_right _ hg
    · apply Finset.mem_union_left
      simp only [good,Finset.mem_filter,hp,true_and] at hg
      push Not at hg
      obtain ⟨r,hr,hru,hrp|⟨hrq,hroot⟩⟩ := hg
      · have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hrp' : r = p := (Nat.dvd_prime hpp).mp hrp |>.resolve_left hr.ne_one
        exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hpp.pos, by omega⟩)
      · have hpn := (Finset.mem_filter.mp hp).1
        have ha : N.factorization p = j-1 := (Finset.mem_filter.mp hp).2.2.1
        have hsum : N.factorization p+1 = j := by rcases hj with rfl | rfl <;> omega
        have h2 : r ≠ 2 := by
          intro hr2
          subst r
          have hpodd : p % 2 = 1 := by
            have hh : ¬ 2 ∣ p := fun hd => hodd (hd.trans (Nat.dvd_of_mem_primeFactors hpn))
            omega
          rcases hj with rfl | rfl
          · simp [rootSum,local_square_sum,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod,hpodd] at hroot
          · simp [rootSum,local_fourth_sum,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod,hpodd] at hroot
        apply Finset.mem_union_right
        apply Finset.mem_biUnion.mpr
        refine ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr.pos,hru⟩,hr,h2,hrq⟩,
          Finset.mem_filter.mpr ⟨hpn,?_⟩⟩
        simpa only [hsum,rootSum] using hroot
  have h := (Finset.card_le_card hc).trans (Finset.card_union_le _ _)
  have h' : (restrictedPrimes N q j t).card ≤ 5*u + good.card := by omega
  exact_mod_cast h'

#print axioms restricted_count_split
end OPN

namespace OPN

/-- Natural-number formulation of the external large sieve. The forbidden
sets consist of actual residue representatives in the range [0,r). -/
def LargeSieveInput : Prop :=
  ∀ (a b u : ℕ) (forbidden : ℕ → Finset ℕ),
  (∀ r : ℕ, r.Prime → r ≤ u → forbidden r ⊆ Finset.range r ∧ (forbidden r).card < r) →
  ((by
    classical
    exact (Finset.Icc a b).filter (fun p => ∀ r : ℕ,
      r.Prime → r ≤ u → p % r ∉ forbidden r) : Finset ℕ).card : ℝ) ≤
    (((Finset.Icc a b).card:ℝ)+(u:ℝ)^2) /
      sieveSum (fun r => ((forbidden r).card:ℝ)/((r:ℝ)-(forbidden r).card)) u

noncomputable def badResidues (j q r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range r).filter (fun x => x = 0 ∨ (r ≠ q ∧ r ∣ rootSum j x))

theorem rootSum_mod (j p r : ℕ) : rootSum j (p%r) % r = rootSum j p % r := by
  unfold rootSum
  induction j with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    rw [Nat.add_mod, Nat.add_mod (∑ k ∈ Finset.range n, p^k) (p^n), ih]
    rw [Nat.pow_mod (p%r) n r, Nat.mod_mod]
    rw [← Nat.pow_mod]

theorem badResidues_iff {j q r p : ℕ} (hr : 0 < r) :
    p % r ∈ badResidues j q r ↔ badAt j q r p := by
  simp only [badResidues,badAt,Finset.mem_filter,Finset.mem_range,Nat.mod_lt _ hr,true_and]
  simp only [Nat.dvd_iff_mod_eq_zero, rootSum_mod]

theorem real_interval_card {Y t : ℝ} (ht : Y ≤ t) (hY : 0 ≤ Y) :
    ((Finset.Icc ⌈Y⌉₊ ⌊t⌋₊).card : ℝ) ≤ t-Y+1 := by
  rw [Nat.card_Icc]
  by_cases h : ⌈Y⌉₊ ≤ ⌊t⌋₊+1
  · have h' : ((⌊t⌋₊+1-⌈Y⌉₊:ℕ):ℝ) = (⌊t⌋₊:ℝ)+1-(⌈Y⌉₊:ℝ) := by
      rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
    rw [h']
    linarith only [Nat.floor_le (hY.trans ht), Nat.le_ceil Y]
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
    linarith

theorem restricted_count_from_large_sieve {N q j : ℕ} {t u : ℝ}
    (hN : N ≠ 0) (hperf : ArithmeticFunction.sigma 1 N = 2*N)
    (he : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = 2 ∨ N.factorization p = 4)
    (hodd : ¬ 2 ∣ N) (hj : j=3 ∨ j=5)
    (hmin : ∀ p ∈ N.primeFactors, Real.exp (241/5) ≤ (p:ℝ))
    (ht : Real.exp (241/5) ≤ t)
    (hu : u = Real.exp (-2)*Real.sqrt t)
    (hS : LargeSieveInput)
    (hcard : ∀ r : ℕ, r.Prime → r ≤ ⌊u⌋₊ → (badResidues j q r).card < r)
    (hG : 0 < sieveSum
      (fun r => ((badResidues j q r).card:ℝ)/((r:ℝ)-(badResidues j q r).card)) ⌊u⌋₊) :
    ((restrictedPrimes N q j t).card:ℝ) ≤ 5*u +
      ((1018316/1000000:ℝ)*t-Real.exp (241/5)+1) /
        sieveSum (fun r => ((badResidues j q r).card:ℝ)/((r:ℝ)-(badResidues j q r).card)) ⌊u⌋₊ := by
  classical
  let Y := Real.exp (241/5)
  have ht0 : 0 ≤ t := (Real.exp_pos _).le.trans ht
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have h := restricted_count_split (u := ⌊u⌋₊) (t := t) hN hperf he hodd hj
  have hs := hS ⌈Y⌉₊ ⌊t⌋₊ ⌊u⌋₊ (badResidues j q) (fun r hr hru =>
    ⟨Finset.filter_subset _ _,hcard r hr hru⟩)
  have hsub : (restrictedPrimes N q j t).filter (fun p =>
      ∀ r : ℕ, r.Prime → r ≤ ⌊u⌋₊ → ¬ badAt j q r p) ⊆
      (Finset.Icc ⌈Y⌉₊ ⌊t⌋₊).filter (fun p => ∀ r : ℕ,
        r.Prime → r ≤ ⌊u⌋₊ → p%r ∉ badResidues j q r) := by
    intro p hp
    obtain ⟨hp,hgood⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn,_,_,hpt⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Nat.ceil_le).mpr (hmin p hpn), (Nat.le_floor_iff ht0).mpr hpt.le⟩, ?_⟩
    intro r hr hru hh
    exact hgood r hr hru ((badResidues_iff hr.pos).mp hh)
  have hcast := (show
    ((Finset.filter (fun p => ∀ r : ℕ, r.Prime → r ≤ ⌊u⌋₊ → ¬ badAt j q r p)
      (restrictedPrimes N q j t)).card:ℝ) ≤
    ((Finset.filter (fun p => ∀ r : ℕ, r.Prime → r ≤ ⌊u⌋₊ → p%r ∉ badResidues j q r)
      (Finset.Icc ⌈Y⌉₊ ⌊t⌋₊)).card:ℝ) by exact_mod_cast Finset.card_le_card hsub)
  have hnum : ((Finset.Icc ⌈Y⌉₊ ⌊t⌋₊).card:ℝ)+(⌊u⌋₊:ℝ)^2 ≤
      (1018316/1000000:ℝ)*t-Y+1 := by
    have hc := real_interval_card ht (Real.exp_pos _).le
    have hf := Nat.floor_le hu0
    have hc' : (⌊u⌋₊:ℝ)^2 ≤ u^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2
    have hu2 : u^2 = Real.exp (-4)*t := by
      rw [hu,mul_pow, Real.sq_sqrt ht0, ← Real.exp_natCast_mul]
      norm_num
    have ht2 := mul_le_mul_of_nonneg_right OPNTable.exp_minus_four_bound.le ht0
    linarith only [hc,hc',hu2,ht2]
  have hfin := (hcast.trans hs).trans (div_le_div_of_nonneg_right hnum hG.le)
  linarith only [h,hfin,Nat.floor_le hu0]

#print axioms restricted_count_from_large_sieve
end OPN
