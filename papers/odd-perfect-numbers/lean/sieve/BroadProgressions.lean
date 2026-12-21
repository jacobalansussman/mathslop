import BroadRetention

namespace OPN

noncomputable def progressResidues (N j m r : ℕ) : Finset ℕ := by
  classical
  exact if m=r then ∅ else
    (Finset.range r).filter (fun a => (m*a+1)%r ∈ broadGoodResidues N j r)

theorem progression_rep {m p : ℕ} (hm : 0<m) (hp : 0<p) (h : p%m=1%m) :
    m*((p-1)/m)+1=p := by
  have hd : m ∣ p-1 := (Nat.modEq_iff_dvd' (by omega : 1≤p)).mp (show 1 ≡ p [MOD m] from h.symm)
  have hd' := Nat.div_mul_cancel hd
  rw [mul_comm]
  omega

theorem progress_bijection {m r : ℕ} (hm : m=1∨m=3∨m=5) (hr : r.Prime) (hne : m≠r) :
    Function.Injective (fun a : Fin r => (⟨(m*a.val+1)%r,Nat.mod_lt _ hr.pos⟩ : Fin r)) := by
  intro a b h
  have h' : (m*a.val+1)%r = (m*b.val+1)%r := congrArg Fin.val h
  haveI : Fact r.Prime := ⟨hr⟩
  have hm0 : (m:ZMod r) ≠ 0 := by
    intro hd
    have hd := (ZMod.natCast_eq_zero_iff m r).mp hd
    rcases hm with rfl|rfl|rfl
    · exact hr.ne_one (Nat.dvd_one.mp hd)
    · exact hne (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).resolve_left hr.ne_one).symm
    · exact hne (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_left hr.ne_one).symm
  have hh : (m:ZMod r)*(a.val:ZMod r)+1 = (m:ZMod r)*(b.val:ZMod r)+1 := by
    have hc := congrArg (fun n : ℕ => (n:ZMod r)) h'
    simpa only [ZMod.natCast_mod, Nat.cast_add,Nat.cast_mul,Nat.cast_one] using hc
  have hv := congrArg ZMod.val (mul_left_cancel₀ hm0 (add_right_cancel hh))
  rw [ZMod.val_natCast_of_lt a.isLt,ZMod.val_natCast_of_lt b.isLt] at hv
  exact Fin.ext hv

theorem progress_card {N j m r : ℕ} (hm : m=1∨m=3∨m=5) (hr : r.Prime) :
    (progressResidues N j m r).card =
      if m=r then 0 else (broadGoodResidues N j r).card := by
  classical
  by_cases h : m=r
  · simp [progressResidues,h]
  rw [if_neg h]
  unfold progressResidues
  rw [if_neg h]
  let f := fun a : Fin r => (⟨(m*a.val+1)%r,Nat.mod_lt _ hr.pos⟩ : Fin r)
  have hI : Function.Injective f := progress_bijection hm hr h
  have hS : Function.Surjective f := Finite.surjective_of_injective hI
  apply Finset.card_bij (fun a _ => (m*a+1)%r)
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro a ha b hb hab
    have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hh : (⟨a,ha'⟩:Fin r) = ⟨b,hb'⟩ := hI (Fin.ext hab)
    exact congrArg Fin.val hh
  · intro b hb
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    obtain ⟨a,ha⟩ := hS ⟨b,hb'⟩
    have he : (m*a.val+1)%r=b := congrArg Fin.val ha
    exact ⟨a.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.isLt,he.symm ▸ hb⟩,he⟩

#print axioms progress_card
end OPN

namespace OPN

noncomputable def countMode (N q j m : ℕ) (E : Finset ℕ) (t : ℝ) : Finset ℕ := by
  classical
  exact (broadAssigned N q j E).filter (fun p => p%m=1%m ∧ (p:ℝ)≤t)

noncomputable def progWeight (N j m r : ℕ) : ℝ :=
  ((progressResidues N j m r).card:ℝ)/((r:ℝ)-(progressResidues N j m r).card)

theorem broad_progression_count {N q j m : ℕ} {E : Finset ℕ} {Y t u : ℝ}
    (hN : N ≠ 0) (hperf : ArithmeticFunction.sigma 1 N=2*N) (ho : ¬2∣N)
    (hj : j=3∨j=5) (hm : m=1∨m=3∨m=5) (hLS : LargeSieveInput)
    (hY : 1≤Y) (ht : Y≤t) (hu : 0≤u)
    (hmin : ∀ p∈N.primeFactors, Y≤(p:ℝ))
    (hG : 0 < sieveSum (progWeight N j m) ⌊u⌋₊) :
    ((countMode N q j m E t).card:ℝ) ≤ u +
      ((t-Y)/m+1+u^2)/sieveSum (progWeight N j m) ⌊u⌋₊ := by
  classical
  let Z := Finset.Icc 1 ⌊u⌋₊
  let P := countMode N q j m E t
  let lo := (Y-1)/(m:ℝ)
  let hi := (t-1)/(m:ℝ)
  let S := (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun a => ∀ r : ℕ,
    r.Prime → r≤⌊u⌋₊ → a%r ∉ progressResidues N j m r)
  have hm0 : 0<m := by rcases hm with rfl|rfl|rfl <;> decide
  have hmp : (0:ℝ)<m := by exact_mod_cast hm0
  have hlo : 0≤lo := div_nonneg (sub_nonneg.mpr hY) hmp.le
  have hlh : lo≤hi := div_le_div_of_nonneg_right (by linarith) hmp.le
  have hsubset : P \ Z ⊆ P := Finset.sdiff_subset
  have hS : (P \ Z).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun p => (p-1)/m)
    · intro p hp
      have hpP := (Finset.mem_sdiff.mp hp).1
      obtain ⟨hpa,hpm,hpt⟩ := Finset.mem_filter.mp hpP
      have hpn := (Finset.mem_filter.mp hpa).1
      have hprime := Nat.prime_of_mem_primeFactors hpn
      have hrep := progression_rep hm0 hprime.pos hpm
      have hlarge : ⌊u⌋₊<p := by
        have hz := (Finset.mem_sdiff.mp hp).2
        by_contra! hh
        exact hz (Finset.mem_Icc.mpr ⟨hprime.pos,hh⟩)
      have hrep' : (m:ℝ)*(((p-1)/m:ℕ):ℝ)+1=(p:ℝ) := by exact_mod_cast hrep
      have hl : lo ≤ (((p-1)/m:ℕ):ℝ) := (div_le_iff₀ hmp).mpr (by linarith only [hrep',hmin p hpn])
      have hh : (((p-1)/m:ℕ):ℝ)≤hi := (le_div_iff₀ hmp).mpr (by linarith only [hrep',hpt])
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hl,(Nat.le_floor_iff (hlo.trans hlh)).mpr hh⟩,?_⟩
      intro r hr hru hh
      by_cases hmr : m=r
      · simp [progressResidues,hmr] at hh
      · have hgood := broad_retained_prime hN hperf ho hj hpa hlarge r hr hru
        unfold progressResidues at hh
        rw [if_neg hmr] at hh
        have hbad := (Finset.mem_filter.mp hh).2
        have hEq : (m*(((p-1)/m)%r)+1)%r=p%r := by
          have hh (a : ℕ) : (m*(a%r)+1)%r=(m*a+1)%r := by
            rw [Nat.add_mod,Nat.add_mod (m*a) 1,
              Nat.mul_mod m (a%r) r,Nat.mod_mod,← Nat.mul_mod]
          exact (hh _).trans (congrArg (fun n : ℕ => n%r) hrep)
        rw [hEq] at hbad
        exact hgood hbad
    · intro a ha b hb hab
      have hap := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1)
      have hbp := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1)
      have ha0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hap.1).1).pos
      have hb0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hbp.1).1).pos
      change (a-1)/m = (b-1)/m at hab
      calc
        a = m*((a-1)/m)+1 := (progression_rep hm0 ha0 hap.2.1).symm
        _ = m*((b-1)/m)+1 := by rw [hab]
        _ = b := progression_rep hm0 hb0 hbp.2.1
  have hcard : P.card ≤ ⌊u⌋₊+S.card := by
    have hsub : P⊆Z ∪ (P\Z) := by intro p hp; by_cases h : p∈Z <;> simp [h,hp]
    have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hz : Z.card=⌊u⌋₊ := by simp [Z]
    omega
  have hfor (r : ℕ) (hr : r.Prime) (_ : r≤⌊u⌋₊) :
      progressResidues N j m r ⊆ Finset.range r ∧ (progressResidues N j m r).card<r := by
    constructor
    · unfold progressResidues
      split_ifs
      · exact Finset.empty_subset _
      · exact Finset.filter_subset _ _
    · rw [progress_card hm hr, broad_good_card hj hr]
      split_ifs
      · exact hr.pos
      · exact hr.one_lt
      · exact OPNTable.localCount_lt hj hr
  have hs := hLS ⌈lo⌉₊ ⌊hi⌋₊ ⌊u⌋₊ (progressResidues N j m) hfor
  change (S.card:ℝ) ≤ _ at hs
  have hnum := real_interval_card hlh hlo
  have he : hi-lo+1 = (t-Y)/m+1 := by unfold hi lo; ring
  rw [he] at hnum
  have hfloor := Nat.floor_le hu
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor 2
  have hfin := hs.trans (div_le_div_of_nonneg_right (add_le_add hnum hsq) hG.le)
  have hcast : (P.card:ℝ) ≤ (⌊u⌋₊:ℝ)+(S.card:ℝ) := by exact_mod_cast hcard
  change _ ≤ _ / sieveSum (progWeight N j m) ⌊u⌋₊ at hfin
  linarith only [hfin,hcast,hfloor]

#print axioms broad_progression_count
end OPN
