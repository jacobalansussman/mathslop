import BroadCounting

namespace OPNTable

noncomputable def broadWeight (N j r : ℕ) : ℝ :=
  if r ∈ N.primeFactors then 1/((r:ℝ)-1) else localWeight j r

theorem broadWeight_at_prime {N j r : ℕ} (hj : j=3 ∨ j=5) (hr : r.Prime) :
    broadWeight N j r =
      ((OPN.broadGoodResidues N j r).card:ℝ)/((r:ℝ)-(OPN.broadGoodResidues N j r).card) := by
  rw [OPN.broad_good_card hj hr]
  unfold broadWeight localWeight
  split_ifs <;> norm_num

noncomputable def zeroWeight (j r : ℕ) : ℝ :=
  if 1<r then min (1/((r:ℝ)-1)) (localWeight j r) else 0

theorem zeroWeight_bounds {j : ℕ} (hj : j=3∨j=5) (r : ℕ) :
    0≤zeroWeight j r ∧ zeroWeight j r ≤ localWeight j r := by
  have ha := localWeight_nonneg hj r
  unfold zeroWeight
  split_ifs with hr
  · have hr' : (1:ℝ)<r := by exact_mod_cast hr
    exact ⟨le_min (by positivity) ha,min_le_right _ _⟩
  · exact ⟨le_rfl,ha⟩

theorem zeroWeight_prime {j r : ℕ} (hj : j=3∨j=5) (hr : r.Prime) :
    zeroWeight j r = 1/((r:ℝ)-1) := by
  have hlt := localCount_lt hj hr
  have hp : (1:ℝ)<r := by exact_mod_cast hr.one_lt
  have hr' : (1:ℝ) ≤ localCount j r := by
    have hh : 1≤localCount j r := by unfold localCount; have h := hr.two_le; split_ifs <;> omega
    exact_mod_cast hh
  have hden : 0 < (r:ℝ)-localCount j r := sub_pos.mpr (by exact_mod_cast hlt)
  unfold zeroWeight localWeight
  rw [if_pos hr.one_lt,min_eq_left]
  apply (div_le_div_iff₀ (sub_pos.mpr hp) hden).mpr
  have hh := mul_nonneg (show 0≤(r:ℝ) by positivity) (show 0≤(localCount j r:ℝ)-1 by linarith)
  nlinarith only [hh]

theorem broad_loss_sum (N : ℕ) {j : ℕ} (hj : j=3∨j=5) (u : ℕ) :
    OPN.sieveSum (localWeight j) u - OPN.sieveSum (broadWeight N j) u ≤
      ∑ r ∈ N.primeFactors, (localWeight j r-zeroWeight j r)*OPN.sieveSum (localWeight j) (u/r) := by
  classical
  have h := OPN.sieve_many_updates_loss (localWeight j) (zeroWeight j)
    N.primeFactors u (fun _ hr => Nat.prime_of_mem_primeFactors hr) (zeroWeight_bounds hj)
  have he : OPN.sieveSum (fun r => if r∈N.primeFactors then zeroWeight j r else localWeight j r) u =
      OPN.sieveSum (broadWeight N j) u := by
    apply sieveSum_congr_primes
    intro r hr _
    unfold broadWeight
    split_ifs <;> simp [zeroWeight_prime hj hr]
  rwa [he] at h

theorem broad_loss_local {j r : ℕ} (hj : j=3∨j=5) (hr : r.Prime) (hrbig : (10:ℝ)^16 ≤ r) :
    localWeight j r-zeroWeight j r ≤
      if r%j=1 then (100001/100000:ℝ)*(j-1)/r else 0 := by
  have hjr : j<r := by
    have h : (j:ℝ)<r := by rcases hj with rfl | rfl <;> norm_num at hrbig ⊢ <;> linarith
    exact_mod_cast h
  have hr1 : (1:ℝ)<r := by exact_mod_cast hr.one_lt
  have hden : 0<(r:ℝ)-j := sub_pos.mpr (by exact_mod_cast hjr)
  have hn : ¬r≤1 := Nat.not_le_of_lt hr.one_lt
  rw [zeroWeight_prime hj hr]
  unfold localWeight localCount
  rw [if_neg hn,if_neg hjr.ne']
  split_ifs with hm
  · have hj0 : 0≤(j:ℝ)-1 := by rcases hj with rfl | rfl <;> norm_num
    have he : (j:ℝ)/((r:ℝ)-j)-1/((r:ℝ)-1) =
        ((j:ℝ)-1)*(r:ℝ)/(((r:ℝ)-j)*((r:ℝ)-1)) := by
      field_simp [hden.ne',(sub_pos.mpr hr1).ne']
      ring
    rw [he]
    have hj5 : (j:ℝ)≤5 := by rcases hj with rfl | rfl <;> norm_num
    have hrel : (r:ℝ)^2 ≤ (100001/100000:ℝ)*(((r:ℝ)-j)*((r:ℝ)-1)) := by
      have hrbig' : (10000000000000000:ℝ) ≤ (r:ℝ) := by simpa only [show (10:ℝ)^16=10000000000000000 by norm_num] using hrbig
      nlinarith only [mul_nonneg (show 0≤(r:ℝ)-j by linarith) (show 0≤5-(j:ℝ) by linarith),
        mul_nonneg (show 0≤(r:ℝ)-1 by linarith) (show 0≤5-(j:ℝ) by linarith),
        mul_nonneg (show 0≤(r:ℝ) by positivity) (show 0≤(r:ℝ)/100000-7 by linarith only [hrbig']),
        show 0≤(j:ℝ) by positivity]
    have hh : (r:ℝ)/(((r:ℝ)-j)*((r:ℝ)-1)) ≤ (100001/100000:ℝ)/r :=
      (div_le_div_iff₀ (mul_pos hden (sub_pos.mpr hr1)) (by positivity)).mpr (by nlinarith only [hrel])
    convert mul_le_mul_of_nonneg_left hh hj0 using 1 <;> ring
  · norm_num

#print axioms broad_loss_sum
#print axioms broad_loss_local
end OPNTable
