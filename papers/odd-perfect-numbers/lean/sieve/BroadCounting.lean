import BroadGlobal
import BroadClosing

namespace OPN

noncomputable def broadAssigned (N q j : ℕ) (E : Finset ℕ) : Finset ℕ := by
  classical
  exact N.primeFactors.filter (fun p => p≠q ∧ p∉E ∧
    j ∣ N.factorization p+1 ∧ (j=3 ∨ ¬3 ∣ N.factorization p+1))

theorem broadAssigned_partition {N q : ℕ} {E : Finset ℕ}
    (h : ∀ p ∈ N.primeFactors, p≠q → p∉E → 3 ∣ N.factorization p+1 ∨ 5 ∣ N.factorization p+1) :
    broadAssigned N q 3 E ∪ broadAssigned N q 5 E =
      (N.primeFactors.erase q) \ E := by
  classical
  ext p
  simp only [broadAssigned,Finset.mem_union,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_erase,
    true_or,and_true]
  constructor
  · rintro (⟨hp,hq,he,_⟩|⟨hp,hq,he,_⟩) <;> exact ⟨⟨hq,hp⟩,he⟩
  · rintro ⟨⟨hq,hp⟩,he⟩
    by_cases h3 : 3 ∣ N.factorization p+1
    · exact Or.inl ⟨hp,hq,he,h3⟩
    · exact Or.inr ⟨hp,hq,he,(h p hp hq he).resolve_left h3,Or.inr h3⟩

theorem broadAssigned_disjoint (N q : ℕ) (E : Finset ℕ) :
    Disjoint (broadAssigned N q 3 E) (broadAssigned N q 5 E) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp hq
  have h3 := (Finset.mem_filter.mp hp).2.2.2.1
  exact ((Finset.mem_filter.mp hq).2.2.2.2.resolve_left (by decide)) h3

noncomputable def broadGoodResidues (N j r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range r).filter (fun x => x=0 ∨ (r∉N.primeFactors ∧ r ∣ rootSum j x))

theorem broad_good_card {N j r : ℕ} (hj : j=3 ∨ j=5) (hr : r.Prime) :
    (broadGoodResidues N j r).card =
      if r ∈ N.primeFactors then 1 else OPNTable.localCount j r := by
  classical
  by_cases hn : r∈N.primeFactors
  · have he : broadGoodResidues N j r = badResidues j r r := by
      ext x
      simp [broadGoodResidues,badResidues,hn]
    rw [he,if_pos hn,OPNTable.special_bad_card _ _ hr]
  · have he : broadGoodResidues N j r = badResidues j 0 r := by
      ext x
      simp [broadGoodResidues,badResidues,hn,hr.ne_zero]
    rw [he,if_neg hn,OPNTable.proved_root_counts j 0 r hj hr hr.ne_zero]

theorem broad_root_never_hits_outside {N q j p r : ℕ} {E : Finset ℕ}
    (hN : N ≠ 0) (hperf : ArithmeticFunction.sigma 1 N=2*N) (ho : ¬2 ∣ N)
    (hj : j=3 ∨ j=5) (hp : p ∈ broadAssigned N q j E)
    (hr : r.Prime) (hrN : r ∉ N.primeFactors) :
    ¬r ∣ rootSum j p := by
  intro h
  have ⟨hpn,_,_,hd,_⟩ := Finset.mem_filter.mp hp
  have hh := rootSum_dvd_perfect hN hperf hpn ho
    (by rcases hj with rfl | rfl <;> decide) hd
  exact hrN (Nat.mem_primeFactors.mpr ⟨hr,h.trans hh,hN⟩)

theorem broad_retained_prime {N q j u p : ℕ} {E : Finset ℕ}
    (hN : N ≠ 0) (hperf : ArithmeticFunction.sigma 1 N=2*N) (ho : ¬2∣N)
    (hj : j=3∨j=5) (hp : p ∈ broadAssigned N q j E) (hu : u<p) :
    ∀ r : ℕ, r.Prime → r≤u → p%r ∉ broadGoodResidues N j r := by
  intro r hr hru hh
  have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  obtain hz|⟨hrN,hroot⟩ := (Finset.mem_filter.mp hh).2
  · have hd := Nat.dvd_iff_mod_eq_zero.mpr hz
    have hh := (Nat.dvd_prime hpp).mp hd
    rcases hh with h|h
    · exact hr.ne_one h
    · omega
  · apply broad_root_never_hits_outside hN hperf ho hj hp hr hrN
    rw [Nat.dvd_iff_mod_eq_zero,rootSum_mod] at hroot
    exact Nat.dvd_iff_mod_eq_zero.mpr hroot

#print axioms broadAssigned_partition
#print axioms broad_retained_prime
end OPN
