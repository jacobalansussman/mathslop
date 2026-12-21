import RestrictedExceptional

namespace OPNTable
open NewBounds

noncomputable def exceptionWeight (E : Finset ℕ) (j r : ℕ) : ℝ :=
  ((OPN.generalResidues E j r).card:ℝ)/((r:ℝ)-(OPN.generalResidues E j r).card)

theorem exception_card {E : Finset ℕ} {j r : ℕ} (hj : j=3∨j=5) (hr : r.Prime) :
    (OPN.generalResidues E j r).card = if r∈E then 1 else localCount j r := by
  classical
  by_cases h : r∈E
  · have he : OPN.generalResidues E j r = OPN.badResidues j r r := by
      ext x
      simp [OPN.generalResidues,OPN.badResidues,h]
    rw [he,if_pos h,special_bad_card _ _ hr]
  · have he : OPN.generalResidues E j r = OPN.badResidues j 0 r := by
      ext x
      simp [OPN.generalResidues,OPN.badResidues,h,hr.ne_zero]
    rw [he,if_neg h,proved_root_counts j 0 r hj hr hr.ne_zero]

theorem exp4835_ge_1e20 : (10:ℝ)^20 ≤ Real.exp (967/20) := by
  have hh := (logsMatch_sound checked_logs_match (n := 10) (by decide) (by decide)).2
  have hv : (logs 10).2≤2330000000000000 := by native_decide
  have hv' : ((logs 10).2:ℝ)≤2330000000000000 := by exact_mod_cast hv
  rw [show (OPNTable.D:ℝ)=1000000000000000 by norm_num [OPNTable.D]] at hh
  change 1000000000000000*Real.log (10:ℝ)≤((logs 10).2:ℝ) at hh
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,Real.log_pow]
  norm_num
  linarith only [hh,hv']

noncomputable def exceptionLoss (j : ℕ) : ℝ := (j-1:ℝ)*(10001/10000*(1/1000)+1/10^15)

theorem retain_exception_weights {N q : ℕ} {E : Finset ℕ}
    (hE : E ⊆ N.primeFactors) (hq : q∈N.primeFactors)
    (hmin : ∀ p∈N.primeFactors, Real.exp (967/20)≤(p:ℝ))
    (hSum : ∑ p∈E,(p:ℝ)⁻¹≤1/1000) {j : ℕ} (hj : j=3∨j=5)
    (u : ℕ) :
    (1-exceptionLoss j)*OPN.sieveSum (localWeight j) u ≤
      OPN.sieveSum (exceptionWeight (insert q E) j) u := by
  classical
  let F := insert q E
  let loss := fun p : ℕ => ((j:ℝ)-1)/((p:ℝ)-1)
  have hF : F⊆N.primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact hq
    · exact hE h
  have hp (p : ℕ) (h : p∈F) : p.Prime := Nat.prime_of_mem_primeFactors (hF h)
  have hbig (p : ℕ) (h : p∈F) : (10:ℝ)^20≤p := exp4835_ge_1e20.trans (hmin p (hF h))
  have h1 (p : ℕ) (h : p∈F) : (1:ℝ)<p := by exact_mod_cast (hp p h).one_lt
  have hj0 : 0≤(j:ℝ)-1 := by rcases hj with rfl|rfl <;> norm_num
  have hj5 : (j:ℝ)≤5 := by rcases hj with rfl|rfl <;> norm_num
  have hf (p : ℕ) (h : p∈F) : 0≤loss p ∧ loss p≤1 ∧
      (1-loss p)*(1+localWeight j p)≤1+zeroWeight j p := by
    have hbig' := hbig p h
    have hBig : (100000000000000000000:ℝ)≤p := by simpa only [show (10:ℝ)^20=100000000000000000000 by norm_num] using hbig'
    have hp1 := h1 p h
    have hpj : j<p := by
      have hh : (j:ℝ)<p := by linarith only [hj5,hBig]
      exact_mod_cast hh
    have hmj : (j:ℝ)<p := by exact_mod_cast hpj
    have hnon : 0≤loss p := div_nonneg hj0 (sub_nonneg.mpr hp1.le)
    refine ⟨hnon,(div_le_one (sub_pos.mpr hp1)).mpr (by linarith only [hmj]),?_⟩
    rw [zeroWeight_prime hj (hp p h)]
    unfold localWeight localCount
    rw [if_neg (Nat.not_le_of_lt (hp p h).one_lt),if_neg (Ne.symm hpj.ne)]
    split_ifs
    · have he := OPN.special_loss_exact hmj hp1
      unfold loss
      apply le_of_eq
      apply (eq_div_iff (show 1+(j:ℝ)/((p:ℝ)-j)≠0 by positivity)).mp
      exact he.symm
    · rw [Nat.cast_one]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
  have hsum : ∑ p∈F,loss p ≤ exceptionLoss j := by
    have hL (p : ℕ) (hp' : p∈E) :
        loss p ≤ ((j:ℝ)-1)*(10001/10000:ℝ)*(p:ℝ)⁻¹ := by
      have hpF : p∈F := Finset.mem_insert_of_mem hp'
      have hBig : (100000000000000000000:ℝ)≤p := by
        simpa only [show (10:ℝ)^20=100000000000000000000 by norm_num] using hbig p hpF
      have h' : 1/((p:ℝ)-1) ≤ (10001/10000:ℝ)/(p:ℝ) :=
        (div_le_div_iff₀ (sub_pos.mpr (h1 p hpF)) (by positivity)).mpr (by linarith only [hBig])
      unfold loss
      convert mul_le_mul_of_nonneg_left h' hj0 using 1 <;> ring
    have hE' := Finset.sum_le_sum hL
    rw [← Finset.mul_sum] at hE'
    have hEh := hE'.trans (mul_le_mul_of_nonneg_left hSum (by positivity))
    have hqL : loss q ≤ ((j:ℝ)-1)/10^15 := by
      exact OPN.special_loss_bound
        ((by norm_num : (10:ℝ)^16≤10^20).trans (hbig q (Finset.mem_insert_self _ _)))
        (by rcases hj with rfl|rfl <;> norm_num)
    by_cases hqe : q∈E
    · rw [show F=E from Finset.insert_eq_of_mem hqe]
      have h := div_nonneg hj0 (show (0:ℝ)≤10^15 by positivity)
      unfold exceptionLoss
      nlinarith only [hEh,h]
    · rw [show F=insert q E from rfl,Finset.sum_insert hqe]
      unfold exceptionLoss
      linarith only [hEh,hqL]
  have h := OPN.sieve_product_retention_additive (localWeight j) (zeroWeight j)
    loss F u hp (zeroWeight_bounds hj) hf
  have he : OPN.sieveSum (fun p => if p∈F then zeroWeight j p else localWeight j p) u =
      OPN.sieveSum (exceptionWeight F j) u := by
    apply sieveSum_congr_primes
    intro r hr _
    unfold exceptionWeight
    rw [exception_card hj hr]
    split_ifs <;> simp [zeroWeight_prime hj hr,localWeight]
  rw [he] at h
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hsum 1)
    (Finset.sum_nonneg fun n _ => OPN.squarefreeWeight_nonneg _ (localWeight_nonneg hj) n)).trans h

#print axioms retain_exception_weights
end OPNTable

namespace OPNTable

theorem exception_count_envelope (hRR : RRBounds) (hLS : OPN.LargeSieveInput)
    {N q j : ℕ} {E : Finset ℕ} (hN : N≠0) (hperf : ArithmeticFunction.sigma 1 N=2*N)
    (ho : ¬2∣N) (hq : q∈N.primeFactors) (hE : E⊆N.primeFactors)
    (hcap : ∀ p∈N.primeFactors, p∉insert q E → N.factorization p≤4)
    (hmin : ∀ p∈N.primeFactors, Real.exp (967/20)≤(p:ℝ))
    (hSum : ∑ p∈E,(p:ℝ)⁻¹≤1/1000) (hj : j=3∨j=5)
    {t : ℝ} (ht : Real.exp (967/20)≤t) :
    let Y := Real.exp (967/20)
    let u := Real.exp (-2)*Real.sqrt t
    let H := Real.log t+OPN.sieveH j
    let L := if t<Real.exp (2*(967/20)+4) then 0 else exceptionLoss j
    ((OPN.generalPrimes N (insert q E) j t).card:ℝ) ≤
      5*u + (OPN.sieveK j/H^(399/200:ℝ))*((1018316/1000000:ℝ)*t-(Y-1)) +
      (OPN.sieveK j/H^(399/200:ℝ))*(L/(1-L)*((1018316/1000000:ℝ)*t)) := by
  classical
  dsimp only
  let Y := Real.exp (967/20)
  let u := Real.exp (-2)*Real.sqrt t
  let H := Real.log t+OPN.sieveH j
  let K := OPN.sieveK j
  let L := if t<Real.exp (2*(967/20)+4) then 0 else exceptionLoss j
  let F := insert q E
  let G := OPN.sieveSum (localWeight j) ⌊u⌋₊
  let M := OPN.sieveSum (exceptionWeight F j) ⌊u⌋₊
  have ht0 : 0<t := (Real.exp_pos _).trans_le ht
  have ht' : Real.exp (241/5)≤t := (Real.exp_le_exp.mpr (by norm_num : (241/5:ℝ)≤967/20)).trans ht
  have hFull : H^(399/200:ℝ)/K ≤ G := by
    have h := full_denominator hj hRR ht'
    simpa [H,K,G,u,OPN.sieveH,OPN.sieveK,shift,add_sub_assoc] using h
  have hH : 0<H^(399/200:ℝ) := by
    simpa [H,OPN.sieveH,add_sub_assoc] using OPN.restricted_sieve_shape_pos ht' hj
  have hK : 0<K := by unfold K OPN.sieveK; split_ifs <;> norm_num
  have hG : 0<G := (div_pos hH hK).trans_le hFull
  have hL : 0≤L ∧ L<1 := by
    unfold L
    split_ifs
    · norm_num
    · rcases hj with rfl|rfl <;> norm_num [exceptionLoss]
  have hRet : (1-L)*G ≤ M := by
    unfold L
    split_ifs with hT
    · rw [sub_zero,one_mul]
      have hu : u<Y := by
        have he : Real.exp (-2)*Real.sqrt (Real.exp (2*(967/20)+4))=Y := by
          unfold Y
          rw [Real.sqrt_eq_rpow,← Real.exp_mul,← Real.exp_add]
          congr 1
          ring
        exact he ▸ mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ht0.le hT) (Real.exp_pos _)
      apply (sieveSum_congr_primes ?_).le
      intro r hr hru
      have hnF : r∉F := by
        intro hh
        have hrN : r∈N.primeFactors := by
          rcases Finset.mem_insert.mp hh with rfl|h
          · exact hq
          · exact hE h
        exact (not_le_of_gt (hu.trans_le (hmin r hrN))) ((Nat.le_floor_iff (by dsimp [u]; positivity)).mp hru)
      simp [exceptionWeight,exception_card hj hr,hnF,localWeight]
    · exact retain_exception_weights hE hq hmin hSum hj ⌊u⌋₊
  have hpos : 0<M := (mul_pos (sub_pos.mpr hL.2) hG).trans_le hRet
  have hcard (p : ℕ) (hp : p.Prime) (_ : p≤⌊u⌋₊) : (OPN.generalResidues F j p).card<p := by
    rw [exception_card hj hp]
    split_ifs
    · exact hp.one_lt
    · exact localCount_lt hj hp
  have hCount := OPN.general_count_from_large_sieve hN hperf hcap ho hj hmin ht rfl hLS hcard hpos
  have hY : 1≤Y := Real.one_le_exp (by norm_num)
  have hNum : 0≤(1018316/1000000:ℝ)*t-Y+1 := by
    have ht' : Y≤t := ht
    nlinarith only [ht',ht0.le]
  exact OPN.sieve_count_after_retention hY hL.1 hL.2 hH hK hNum hFull hRet hCount

#print axioms exception_count_envelope
end OPNTable
