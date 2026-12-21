import DenCertValuation
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Tauto
namespace DenCert

theorem pow_mod_one_iff (p q k : ℕ) (hq : 1 < q) :
    p^k % q = 1 ↔ (p : ZMod q)^k = 1 := by
  have h := ZMod.natCast_eq_natCast_iff' (p^k) 1 q
  simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hq] using h.symm

theorem checked_order_eq (p : ℕ) (e : OrdEntry) (hq : 1 < e.q)
    (hc : orderCheck p e = true) : orderOf (p : ZMod e.q) = e.d := by
  simp only [orderCheck, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    decide_eq_true_eq] at hc
  have hd : 0 < e.d := by tauto
  have hpow : (p : ZMod e.q)^e.d = 1 :=
    (pow_mod_one_iff p e.q e.d hq).mp (by tauto)
  have hdiv : orderOf (p : ZMod e.q) ∣ e.d := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < orderOf (p : ZMod e.q) := Nat.pos_of_dvd_of_pos hdiv hd
  have hle : orderOf (p : ZMod e.q) ≤ e.d := Nat.le_of_dvd hd hdiv
  by_contra hne
  have hlt : orderOf (p : ZMod e.q) < e.d := by omega
  have hmem : orderOf (p : ZMod e.q) ∈ (List.range e.d).drop 1 := by
    simp only [List.mem_drop_iff_getElem]
    exact ⟨orderOf (p : ZMod e.q)-1, by simp; omega, by simp; omega⟩
  have hall : ((List.range e.d).drop 1).all
      (fun j => e.d % j != 0 || p^j % e.q != 1) = true := by tauto
  have hh := List.all_eq_true.mp hall _ hmem
  have hz : e.d % orderOf (p : ZMod e.q) = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have ho : p ^ orderOf (p : ZMod e.q) % e.q = 1 :=
    (pow_mod_one_iff _ _ _ hq).mpr (pow_orderOf_eq_one _)
  simp [hz,ho] at hh

theorem checked_order_dvd_iff (p : ℕ) (e : OrdEntry) (hq : 1 < e.q)
    (hc : orderCheck p e = true) (k : ℕ) :
    e.d ∣ k ↔ (p : ZMod e.q)^k = 1 := by
  rw [← checked_order_eq p e hq hc, orderOf_dvd_iff_pow_eq_one]

#print axioms checked_order_eq
end DenCert

