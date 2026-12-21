import DenCertEngine
import DenCertGlobal
namespace DenCert

theorem valFuel_spec (q fuel n : ℕ) (hq : q.Prime) (hn : 0 < n)
    (hf : n < 2^fuel) : valFuel q fuel n = n.factorization q := by
  induction fuel generalizing n with
  | zero => simp at hf; omega
  | succ fuel ih =>
    by_cases hd : q ∣ n
    · have hmod : n%q=0 := Nat.mod_eq_zero_of_dvd hd
      have hnq : 0 < n/q := Nat.div_pos (Nat.le_of_dvd hn hd) hq.pos
      have hsmall : n/q < 2^fuel := by
        apply (Nat.div_lt_iff_lt_mul hq.pos).2
        have hq2 := hq.two_le
        rw [pow_succ] at hf
        nlinarith
      have hmul : n = q*(n/q) := by
        exact (Nat.mul_div_cancel' hd).symm
      have hfac : n.factorization q = 1+(n/q).factorization q := by
        conv_lhs => rw [hmul]
        rw [Nat.factorization_mul hq.ne_zero hnq.ne']
        simp [hq]
      simp [valFuel, hn, hmod, ih _ hnq hsmall, hfac]
    · have hmod : n%q ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hd
      simp [valFuel, hn, hmod, Nat.factorization_eq_zero_of_not_dvd hd]

theorem val_spec (q n : ℕ) (hq : q.Prime) (hn : n ≠ 0) :
    val q n = n.factorization q :=
  valFuel_spec q _ n hq (Nat.pos_of_ne_zero hn) Nat.lt_log2_self

#print axioms val_spec
end DenCert

