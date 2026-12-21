import StrongEnd
import OPNFinal

namespace OPNTable
open NewBounds

theorem exceptional_count_30quintillion
    (hRR : RRBounds) (hLS : OPN.LargeSieveInput)
    {N q : ℕ} (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N) (ho : ¬2∣N)
    (hmin : ∀ p∈N.primeFactors, (10^22:ℕ)≤p) :
    (3*10^19:ℕ) < (N.primeFactors.filter (fun p =>
      p≠q ∧ ¬3 ∣ N.factorization p+1 ∧ ¬5 ∣ N.factorization p+1)).card := by
  classical
  let s := N.primeFactors.filter (fun p =>
      p≠q ∧ ¬3 ∣ N.factorization p+1 ∧ ¬5 ∣ N.factorization p+1)
  have hm (p : ℕ) (hp : p∈N.primeFactors) : Real.exp (6332/125)≤(p:ℝ) := by
    have hh : (10^22:ℝ)≤p := by exact_mod_cast hmin p hp
    apply le_trans _ hh
    have h := logsPure_enclosure (n := 10^22) (by decide)
    have hc : 50656000000000000 ≤ (logsPure (10^22)).1 := by native_decide
    have hc' : (50656000000000000:ℝ) ≤ ((logsPure (10^22)).1:ℝ) := by exact_mod_cast hc
    have hC := hc'.trans h.1
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp]
    rw [show (OPNTable.D:ℝ)=1000000000000000 by norm_num [OPNTable.D]] at hC
    rw [Nat.cast_pow,Nat.cast_ofNat] at hC
    have hR : (50656000000000000:ℝ)/1000000000000000≤Real.log ((10:ℝ)^22) :=
      (div_le_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using hC)
    convert hR using 1 <;> norm_num
  have hMass := strong_least_prime_505_or_exceptional_mass (q := q) hRR hLS hN hperf ho hm
  have hU : (∑ p∈s,(p:ℝ)⁻¹) ≤ (s.card:ℝ)*(10^22:ℝ)⁻¹ := by
    calc
      _ ≤ ∑ _p∈s,(10^22:ℝ)⁻¹ := Finset.sum_le_sum fun p hp => inv_anti₀ (by positivity)
        (by exact_mod_cast hmin p (Finset.mem_filter.mp hp).1)
      _ = _ := by simp
  change (3/1000:ℝ)<(∑ p∈s,(p:ℝ)⁻¹) at hMass
  have hc : (30000000000000000000:ℝ)<(s.card:ℝ) := by
    rw [show (10^22:ℝ)⁻¹ = 1/10000000000000000000000 by norm_num] at hU
    linarith only [hMass,hU]
  exact_mod_cast hc

#print axioms exceptional_count_30quintillion
end OPNTable
