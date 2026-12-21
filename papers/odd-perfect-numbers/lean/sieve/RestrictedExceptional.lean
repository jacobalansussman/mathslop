import BroadEnd

namespace OPN

theorem sieve_product_retention_additive (a w f : ℕ → ℝ) (R : Finset ℕ) (u : ℕ)
    (hR : ∀ p∈R, p.Prime)
    (hw : ∀ p, 0≤w p ∧ w p≤a p)
    (hf : ∀ p∈R, 0≤f p ∧ f p≤1 ∧ (1-f p)*(1+a p)≤1+w p) :
    (1-∑ p∈R,f p)*sieveSum a u ≤
      sieveSum (fun p => if p∈R then w p else a p) u := by
  have h := NewBounds.sieve_product_retention a w (fun p => 1-f p) R u hR hw
    (fun p hp => ⟨sub_nonneg.mpr (hf p hp).2.1,(hf p hp).2.2⟩)
  exact (mul_le_mul_of_nonneg_right (product_retention R f (fun p hp => ⟨(hf p hp).1,(hf p hp).2.1⟩))
    (Finset.sum_nonneg fun n _ => squarefreeWeight_nonneg a (fun p => (hw p).1.trans (hw p).2) n)).trans h

theorem bounded_receiver_exceptions {N u : ℕ} (hn : N≠0)
    (hperf : ArithmeticFunction.sigma 1 N=2*N) {E R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 u)
    (hr : ∀ r∈R, r.Prime ∧ r≠2 ∧ r∉E)
    (hcap : ∀ r∈N.primeFactors, r∉E → N.factorization r≤4) :
    (R.biUnion fun r => N.primeFactors.filter (fun p =>
      r ∣ ∑ k ∈ Finset.range (N.factorization p+1), p^k)).card ≤ 4*u := by
  apply bad_root_union_bound hn hperf R hR (fun r h => ⟨(hr r h).1,(hr r h).2.1⟩)
  intro r hr'
  by_cases h : r∈N.primeFactors
  · exact hcap r h (hr r hr').2.2
  · have hh : ¬r∣N := fun hd => h (Nat.mem_primeFactors.mpr ⟨(hr r hr').1,hd,hn⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hh]

end OPN

namespace OPN

def generalBadAt (E : Finset ℕ) (j r p : ℕ) : Prop :=
  r ∣ p ∨ (r∉E ∧ r ∣ rootSum j p)

noncomputable def generalPrimes (N : ℕ) (E : Finset ℕ) (j : ℕ) (t : ℝ) : Finset ℕ := by
  classical
  exact N.primeFactors.filter (fun p => p∉E ∧ N.factorization p=j-1 ∧ (p:ℝ)<t)

noncomputable def generalResidues (E : Finset ℕ) (j r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range r).filter (fun x => x=0 ∨ (r∉E ∧ r ∣ rootSum j x))

theorem generalResidues_iff {E : Finset ℕ} {j r p : ℕ} (hr : 0<r) :
    p%r ∈ generalResidues E j r ↔ generalBadAt E j r p := by
  simp only [generalResidues,generalBadAt,Finset.mem_filter,Finset.mem_range,Nat.mod_lt _ hr,true_and]
  simp only [Nat.dvd_iff_mod_eq_zero,rootSum_mod]
theorem general_count_split {N j u : ℕ} {t : ℝ} {E : Finset ℕ}
    (hN : N ≠ 0) (hperf : ArithmeticFunction.sigma 1 N = 2*N)
    (he : ∀ p ∈ N.primeFactors, p ∉ E → N.factorization p ≤ 4)
    (hodd : ¬ 2 ∣ N)
    (hj : j=3 ∨ j=5) :
    ((generalPrimes N E j t).card : ℝ) ≤ 5*u +
      ((by
        classical
        exact (generalPrimes N E j t).filter (fun p =>
          ∀ r : ℕ, r.Prime → r ≤ u → ¬ generalBadAt E j r p) : Finset ℕ).card : ℝ) := by
  classical
  let R := (Finset.Icc 1 u).filter (fun r => r.Prime ∧ r ≠ 2 ∧ r ∉ E)
  let Z := Finset.Icc 1 u
  let good := (generalPrimes N E j t).filter (fun p =>
    ∀ r : ℕ, r.Prime → r ≤ u → ¬ generalBadAt E j r p)
  let exceptions := Z ∪ (R.biUnion fun r => N.primeFactors.filter (fun p =>
    r ∣ ∑ k ∈ Finset.range (N.factorization p+1), p^k))
  have hE : exceptions.card ≤ 5*u := by
    have hr : ∀ r ∈ R, r.Prime ∧ r≠2 ∧ r∉E := fun _ h => (Finset.mem_filter.mp h).2
    have hroots := bounded_receiver_exceptions (R := R) hN hperf (Finset.filter_subset _ _) hr he
    have hz : Z.card=u := by simp [Z]
    have hh := Finset.card_union_le Z (R.biUnion fun r => N.primeFactors.filter (fun p =>
      r ∣ ∑ k ∈ Finset.range (N.factorization p+1), p^k))
    change exceptions.card ≤ _ at hh
    omega
  have hc : generalPrimes N E j t ⊆ exceptions ∪ good := by
    intro p hp
    by_cases hg : p ∈ good
    · exact Finset.mem_union_right _ hg
    · apply Finset.mem_union_left
      simp only [good,Finset.mem_filter,hp,true_and] at hg
      push Not at hg
      obtain ⟨r,hr,hru,hrp|⟨hrE,hroot⟩⟩ := hg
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
        refine ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr.pos,hru⟩,hr,h2,hrE⟩,
          Finset.mem_filter.mpr ⟨hpn,?_⟩⟩
        simpa only [hsum,rootSum] using hroot
  have h := (Finset.card_le_card hc).trans (Finset.card_union_le _ _)
  have h' : (generalPrimes N E j t).card ≤ 5*u + good.card := by omega
  exact_mod_cast h'

theorem general_count_from_large_sieve {N j : ℕ} {E : Finset ℕ} {t u : ℝ}
    (hN : N ≠ 0) (hperf : ArithmeticFunction.sigma 1 N = 2*N)
    (he : ∀ p ∈ N.primeFactors, p ∉ E → N.factorization p ≤ 4)
    (hodd : ¬ 2 ∣ N) (hj : j=3 ∨ j=5)
    (hmin : ∀ p ∈ N.primeFactors, Real.exp (967/20) ≤ (p:ℝ))
    (ht : Real.exp (967/20) ≤ t)
    (hu : u = Real.exp (-2)*Real.sqrt t)
    (hS : LargeSieveInput)
    (hcard : ∀ r : ℕ, r.Prime → r ≤ ⌊u⌋₊ → (generalResidues E j r).card < r)
    (hG : 0 < sieveSum
      (fun r => ((generalResidues E j r).card:ℝ)/((r:ℝ)-(generalResidues E j r).card)) ⌊u⌋₊) :
    ((generalPrimes N E j t).card:ℝ) ≤ 5*u +
      ((1018316/1000000:ℝ)*t-Real.exp (967/20)+1) /
        sieveSum (fun r => ((generalResidues E j r).card:ℝ)/((r:ℝ)-(generalResidues E j r).card)) ⌊u⌋₊ := by
  classical
  let Y := Real.exp (967/20)
  have ht0 : 0 ≤ t := (Real.exp_pos _).le.trans ht
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have h := general_count_split (u := ⌊u⌋₊) (t := t) hN hperf he hodd hj
  have hs := hS ⌈Y⌉₊ ⌊t⌋₊ ⌊u⌋₊ (generalResidues E j) (fun r hr hru =>
    ⟨Finset.filter_subset _ _,hcard r hr hru⟩)
  have hsub : (generalPrimes N E j t).filter (fun p =>
      ∀ r : ℕ, r.Prime → r ≤ ⌊u⌋₊ → ¬ generalBadAt E j r p) ⊆
      (Finset.Icc ⌈Y⌉₊ ⌊t⌋₊).filter (fun p => ∀ r : ℕ,
        r.Prime → r ≤ ⌊u⌋₊ → p%r ∉ generalResidues E j r) := by
    intro p hp
    obtain ⟨hp,hgood⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn,_,_,hpt⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Nat.ceil_le).mpr (hmin p hpn), (Nat.le_floor_iff ht0).mpr hpt.le⟩, ?_⟩
    intro r hr hru hh
    exact hgood r hr hru ((generalResidues_iff hr.pos).mp hh)
  have hcast := (show
    ((Finset.filter (fun p => ∀ r : ℕ, r.Prime → r ≤ ⌊u⌋₊ → ¬ generalBadAt E j r p)
      (generalPrimes N E j t)).card:ℝ) ≤
    ((Finset.filter (fun p => ∀ r : ℕ, r.Prime → r ≤ ⌊u⌋₊ → p%r ∉ generalResidues E j r)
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


#print axioms general_count_from_large_sieve
end OPN
