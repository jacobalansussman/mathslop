import RestrictedRetention
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace OPNTable
open Polynomial

theorem rootSum_cast {r j p : ℕ} :
    (OPN.rootSum j p : ZMod r) = ∑ k ∈ Finset.range j, (p:ZMod r)^k := by
  simp [OPN.rootSum,Nat.cast_sum]

theorem geometric_relation {r j : ℕ} (hj : j=3 ∨ j=5) (x : ZMod r) :
    (∑ k ∈ Finset.range j, x^k)*(x-1)=x^j-1 := by
  rcases hj with rfl | rfl <;> simp [Finset.sum_range_succ] <;> ring

theorem forbidden_mem_pow {j q r p : ℕ} (hj : j=3 ∨ j=5) (hr : r.Prime)
    (hrq : r≠q) (hp : p<r) (hp1 : p≠1) :
    p ∈ OPN.badResidues j q r ↔
      (if p=0 then (1:ZMod r) else (p:ZMod r))^j = 1 := by
  classical
  haveI : Fact r.Prime := ⟨hr⟩
  by_cases h0 : p=0
  · subst p
    simp [OPN.badResidues,hr.pos]
  have h1 : (p:ZMod r) ≠ 1 := by
    intro h
    have hh := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hp,ZMod.val_one] at hh
    exact hp1 hh
  simp only [OPN.badResidues,Finset.mem_filter,Finset.mem_range,hp,true_and,hrq,h0,false_or,
    if_false,← ZMod.natCast_eq_zero_iff,rootSum_cast]
  have hrel := geometric_relation hj (p:ZMod r)
  constructor
  · intro h
    rw [h.2, zero_mul] at hrel
    exact sub_eq_zero.mp hrel.symm
  · intro h
    rw [h,sub_self] at hrel
    exact ⟨hrq,(mul_eq_zero.mp hrel).resolve_right (sub_ne_zero.mpr h1)⟩

theorem distinct_mod_count {j q r : ℕ} (hj : j=3 ∨ j=5)
    (hr : r.Prime) (hrq : r≠q) (hrj : r≠j) :
    (OPN.badResidues j q r).card =
      (if r % j=1 then j else 1) := by
  classical
  haveI : Fact r.Prime := ⟨hr⟩
  have hj0 : 0 < j := by rcases hj with rfl | rfl <;> decide
  have hjp : j.Prime := by rcases hj with rfl | rfl <;> decide
  let f := fun p : ℕ => if p=0 then (1:ZMod r) else (p:ZMod r)
  have hone (p : ℕ) (h : p ∈ OPN.badResidues j q r) : p ≠ 1 := by
    intro e
    subst p
    have hz : r ∣ j := by simpa [OPN.rootSum,hrq] using (Finset.mem_filter.mp h).2
    exact hrj (((Nat.dvd_prime hjp).mp hz).resolve_left hr.ne_one)
  have hcard : (OPN.badResidues j q r).card = (nthRootsFinset j (1:ZMod r)).card := by
    apply Finset.card_bij (fun p _ => f p)
    · intro p hp
      rw [mem_nthRootsFinset hj0]
      exact (forbidden_mem_pow hj hr hrq (Finset.mem_range.mp (Finset.mem_filter.mp hp).1) (hone p hp)).mp hp
    · intro a ha b hb hab
      have ha' := (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      have hb' := (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
      have hv (n : ℕ) (hn : n<r) : (f n).val = if n=0 then 1 else n := by
        unfold f
        split_ifs <;> simp [ZMod.val_natCast_of_lt hn,ZMod.val_one]
      have h := congrArg ZMod.val hab
      rw [hv a ha',hv b hb'] at h
      have hna := hone a ha
      have hnb := hone b hb
      split_ifs at h <;> omega
    · intro x hx
      have hp := (mem_nthRootsFinset hj0 _).mp hx
      by_cases h1 : x=1
      · refine ⟨0,by simp [OPN.badResidues,hr.pos],by simp [f,h1]⟩
      · have hv1 : x.val ≠ 1 := by
          intro he
          apply h1
          rw [← ZMod.natCast_zmod_val x,he,Nat.cast_one]
        have hz : x ≠ 0 := by
          intro hz
          simp [hz,zero_pow hj0.ne'] at hp
        have hv : x.val ≠ 0 := by
          intro h
          exact hz ((ZMod.natCast_zmod_val x).symm.trans (by simp [h]))
        have hf : f x.val = x := by simp [f,hv,ZMod.natCast_zmod_val]
        exact ⟨x.val,(forbidden_mem_pow hj hr hrq x.val_lt hv1).mpr (by change (f x.val)^j = 1; rw [hf,hp]),hf⟩
  rw [hcard]
  have hd : j ∣ r-1 ↔ r%j=1 := by
    have h1 : 1<j := hjp.one_lt
    have hr2 := hr.two_le
    rcases hj with rfl | rfl <;> omega
  by_cases h : r%j=1
  · rw [if_pos h]
    have hd' : j ∣ Fintype.card (ZMod r)ˣ := by rw [ZMod.card_units]; exact hd.mpr h
    letI : Fact j.Prime := ⟨hjp⟩
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := (ZMod r)ˣ) j hd'
    have hh : IsPrimitiveRoot x j := IsPrimitiveRoot.iff_orderOf.mpr hx
    exact (IsPrimitiveRoot.coe_units_iff.mpr hh).card_nthRootsFinset
  · rw [if_neg h]
    have hs : nthRootsFinset j (1:ZMod r) = {1} := by
      ext x
      simp only [mem_nthRootsFinset hj0,Finset.mem_singleton]
      constructor
      · intro hx
        by_contra h1
        haveI : Fact j.Prime := ⟨hjp⟩
        have ho : orderOf x = j := orderOf_eq_prime hx h1
        have hz : x ≠ 0 := by intro hz; simp [hz,zero_pow hj0.ne'] at hx
        apply h
        apply hd.mp
        simpa [ho] using ZMod.orderOf_dvd_card_sub_one hz
      · rintro rfl
        exact one_pow _
    simp [hs]

theorem proved_root_counts : RootCountsInput := by
  intro j q r hj hr hrq
  by_cases he : r=j
  · subst r
    have hh : OPN.badResidues j q j =
        ((Finset.range j).filter (fun x => x=0 ∨ j ∣ OPN.rootSum j x)) := by
      ext n
      simp [OPN.badResidues,hrq]
    rw [hh]
    rcases hj with rfl | rfl <;> decide
  · rw [distinct_mod_count hj hr hrq he]
    have hp := hr.two_le
    simp [localCount,show ¬r≤1 by omega,he]

#print axioms proved_root_counts
end OPNTable
