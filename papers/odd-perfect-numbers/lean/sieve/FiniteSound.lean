import SquarefreeWeights

namespace OPN

/-- A logarithm increment bound used in the finite integral certificate. -/
theorem log_step_lower {t : ℝ} (ht : 0 < t) :
    2/(2*t+1) + 2/(3*(2*t+1)^3) ≤ Real.log ((t+1)/t) := by
  let z : ℝ := 1/(2*t+1)
  have hp : 0 < 2*t+1 := by linarith
  have h0 : 0 ≤ z := by dsimp [z]; positivity
  have h1 : z < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hh := Real.sum_range_le_log_div h0 h1 2
  have hz : (1+z)/(1-z) = (t+1)/t := by
    dsimp [z]
    field_simp [ht.ne',hp.ne']
    <;> ring
  rw [hz] at hh
  norm_num [Finset.sum_range_succ] at hh
  have h : 2/(2*t+1) + 2/(3*(2*t+1)^3) = 2*(z+z^3/3) := by
    dsimp [z]
    field_simp [hp.ne']
    <;> ring
  rw [h]
  linarith only [hh]

/-- A rounded-down certificate for the reciprocal factor in a squarefree weight. -/
theorem rounded_weight_sound {D w ρ p n : ℕ} {R : ℝ}
    (hp : ρ < p) (hw : (w : ℝ) ≤ (D : ℝ)*R)
    (hn : n = ρ*w/(p-ρ)) :
    (n : ℝ) ≤ (D : ℝ)*((ρ : ℝ)/((p : ℝ)-(ρ : ℝ))*R) := by
  have hd : (0 : ℝ) < (p : ℝ)-(ρ : ℝ) := by exact sub_pos.mpr (by exact_mod_cast hp)
  have hnat : n*(p-ρ) ≤ ρ*w := by rw [hn]; exact Nat.div_mul_le_self _ _
  have hn' : (n : ℝ)*((p : ℝ)-(ρ : ℝ)) ≤ (ρ : ℝ)*(w : ℝ) := by
    have hcast : ((n*(p-ρ) : ℕ) : ℝ) ≤ ((ρ*w : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_sub hp.le] using hcast
  have hdiv := (le_div_iff₀ hd).mpr hn'
  have hx : (ρ : ℝ)*(w : ℝ) ≤ (ρ : ℝ)*((D : ℝ)*R) :=
    mul_le_mul_of_nonneg_left hw (by positivity)
  have hfin := hdiv.trans (div_le_div_of_nonneg_right hx hd.le)
  convert hfin using 1 <;> ring

#print axioms log_step_lower
#print axioms rounded_weight_sound
/-- Kernel proof of the 15-term logarithm series enclosure used by the
fixed-point checker, before accounting for its rounding. -/
theorem log_series_enclosure {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    let S := 2 * ∑ i ∈ Finset.range 15, z^(2*i+1) / (2*i+1)
    S ≤ Real.log ((1+z)/(1-z)) ∧
      Real.log ((1+z)/(1-z)) ≤ S + 4/10^15 := by
  dsimp only
  have h1 : z < 1 := by linarith
  have q := Real.sum_range_le_log_div hz h1 15
  have r := Real.log_div_le_sum_range_add hz h1 15
  constructor
  · linarith only [q]
  · have hp : 0 ≤ z^31 := pow_nonneg hz _
    have hden : (8/9:ℝ) ≤ 1-z^2 := by
      nlinarith [pow_le_pow_left₀ hz hz' 2]
    have ht : z^31/(1-z^2) ≤ ((1/3:ℝ)^31)/(8/9) :=
      (div_le_div_of_nonneg_left hp (by norm_num) hden).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hz hz' 31) (by norm_num))
    have hh : 2 * (((1/3:ℝ)^31)/(8/9)) ≤ 4/10^15 := by norm_num
    norm_num at r
    linarith only [r,ht,hh]

#print axioms log_series_enclosure

end OPN


namespace OPN
/-- One fixed-point multiplication incurs less than one new unit of
rounding error; previous error is multiplied by the exact factor. -/
theorem floor_mul_error {a b w : ℕ} (hb : 0 < b) {x E : ℝ}
    (h₀ : (w : ℝ) ≤ x) (h₁ : x ≤ (w : ℝ) + E) :
    let y := w*a/b
    (y : ℝ) ≤ x*((a : ℝ)/b) ∧
      x*((a : ℝ)/b) ≤ (y : ℝ) + (1 + E*((a : ℝ)/b)) := by
  intro y
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hl : y*b ≤ w*a := Nat.div_mul_le_self _ _
  have hu : w*a < (y+1)*b := by
    exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self y)
  have hl' : (y:ℝ)*(b:ℝ) ≤ (w:ℝ)*(a:ℝ) := by exact_mod_cast hl
  have hu' : (w:ℝ)*(a:ℝ) < ((y:ℝ)+1)*(b:ℝ) := by exact_mod_cast hu
  have hLow := (le_div_iff₀ hb').mpr hl'
  have hHigh := (div_lt_iff₀ hb').mpr hu'
  have hMon₀ := mul_le_mul_of_nonneg_right h₀ (div_nonneg (Nat.cast_nonneg a) hb'.le)
  have hMon₁ := mul_le_mul_of_nonneg_right h₁ (div_nonneg (Nat.cast_nonneg a) hb'.le)
  rw [← mul_div_assoc] at hMon₀ hMon₁
  constructor
  · exact hLow.trans hMon₀
  · rw [← mul_div_assoc]
    have hE : ((w:ℝ)+E)*((a:ℝ)/(b:ℝ)) =
        (w:ℝ)*(a:ℝ)/(b:ℝ) + E*((a:ℝ)/(b:ℝ)) := by ring
    rw [hE] at hMon₁
    linarith only [hMon₁,hHigh]

#print axioms floor_mul_error
end OPN

namespace OPN
/-- Pointwise induction for any verified factor table and rounded weight
recurrence. A factor table can supply its own separately checked proof
that each factor is prime and divides the index. -/
theorem weight_table_sound (D : ℕ) (w rho f : ℕ → ℕ) (X : ℕ)
    (h1 : w 1 ≤ D)
    (hf : ∀ n, 1 < n → n ≤ X → (f n).Prime ∧ f n ∣ n)
    (hr : ∀ p, p.Prime → rho p < p)
    (hrec : ∀ n, 1 < n → n ≤ X → w n =
      if f n ∣ n/f n then 0
      else rho (f n) * w (n/f n) / (f n-rho (f n))) :
    ∀ n, 0 < n → n ≤ X →
      (w n : ℝ) ≤ (D : ℝ)*squarefreeWeight
        (fun p => (rho p : ℝ)/((p : ℝ)-(rho p : ℝ))) n := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hnX
    by_cases he : n = 1
    · subst n
      simpa [squarefreeWeight] using (show (w 1 : ℝ) ≤ (D : ℝ) by exact_mod_cast h1)
    let p := f n
    let m := n/p
    let a := fun p => (rho p : ℝ)/((p : ℝ)-(rho p : ℝ))
    change (w n : ℝ) ≤ (D : ℝ)*squarefreeWeight a n
    have hgt : 1 < n := by omega
    have hp := (hf n hgt hnX).1
    have hpdiv := (hf n hgt hnX).2
    have hpm : p*m=n := by dsimp [m]; rw [mul_comm, Nat.div_mul_cancel hpdiv]
    have hm : 0 < m := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at hpm; omega
    have hm_lt : m < n := Nat.div_lt_self hn hp.one_lt
    have hh := ih m hm_lt hm (hm_lt.le.trans hnX)
    have hrec' := hrec n hgt hnX
    change w n = (if p ∣ m then 0 else rho p*w m/(p-rho p)) at hrec'
    by_cases hpn : p ∣ m
    · rw [if_pos hpn] at hrec'
      rw [hrec', Nat.cast_zero]
      apply mul_nonneg (Nat.cast_nonneg _)
      unfold squarefreeWeight
      split_ifs with hs
      · have hh' : Squarefree (p*m) := by rwa [hpm]
        exact False.elim ((hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hh')) hpn)
      · exact le_rfl
    · rw [if_neg hpn] at hrec'
      have hbound := rounded_weight_sound (hr p hp) hh hrec'
      by_cases hsm : Squarefree m
      · have hw : squarefreeWeight a n = a p * squarefreeWeight a m := by
          calc
            _ = squarefreeWeight a (p*m) := congrArg (squarefreeWeight a) hpm.symm
            _ = _ := squarefreeWeight_mul_prime a hp hsm hpn
        rw [hw]
        exact hbound
      · have hsn : ¬Squarefree n := by
          intro hh'
          rw [← hpm] at hh'
          exact hsm ((Nat.squarefree_mul (Nat.coprime_of_squarefree_mul hh')).mp hh').2
        simpa [squarefreeWeight, hsm, hsn] using hbound

#print axioms weight_table_sound
end OPN

namespace OPN
theorem weight_prefix_sound {D X : ℕ} (w a : ℕ → ℝ)
    (h : ∀ n, 1 ≤ n → n ≤ X → w n ≤ (D:ℝ)*squarefreeWeight a n)
    (hzero : ∀ n, 1 ≤ n → n ≤ X → ¬ Squarefree n → w n = 0)
    (m : ℕ) (hm : m ≤ X) :
    (∑ n ∈ Finset.Icc 1 m, w n) ≤ (D:ℝ)*sieveSum a m := by
  classical
  unfold sieveSum
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro n hn
  have hi := Finset.mem_Icc.mp hn
  by_cases hs : Squarefree n
  · simpa [hs] using h n hi.1 (hi.2.trans hm)
  · simp [hs, hzero n hi.1 (hi.2.trans hm) hs]

#print axioms weight_prefix_sound
end OPN

namespace OPN
theorem rounded_integral_step_sound {D Q n l : ℕ} {G z : ℝ}
    (hQ : (Q : ℝ) ≤ (D : ℝ)*G) (hG : 0 ≤ G)
    (hl : (2 : ℝ)/((l : ℝ)*(n : ℝ)^l) ≤ z)
    (hden : 0 < l*n^l) :
    ((2*Q/(l*n^l) : ℕ) : ℝ) ≤ (D : ℝ)*G*z := by
  have hd : (0 : ℝ) < (l : ℝ)*(n : ℝ)^l := by exact_mod_cast hden
  have h := Nat.div_mul_le_self (2*Q) (l*n^l)
  have hh : ((2*Q/(l*n^l) : ℕ) : ℝ)*((l : ℝ)*(n : ℝ)^l) ≤ 2*(Q : ℝ) := by
    exact_mod_cast h
  have ha : 0 ≤ (D : ℝ)*G := mul_nonneg (Nat.cast_nonneg _) hG
  refine ((le_div_iff₀ hd).mpr hh).trans ?_
  rw [show 2*(Q : ℝ)/((l : ℝ)*(n : ℝ)^l) =
    (Q : ℝ)*(2/((l : ℝ)*(n : ℝ)^l)) by ring]
  exact (mul_le_mul_of_nonneg_right hQ (div_nonneg (by norm_num) hd.le)).trans
    (mul_le_mul_of_nonneg_left hl ha)
#print axioms rounded_integral_step_sound
end OPN

namespace OPN
/-- At the start cutoff, the weighted log steps telescope to the
truncated continuous primitive, with the last endpoint having weight zero. -/
theorem log_step_telescopes {m X : ℕ} (hm : 0 < m) (hmX : m ≤ X) :
    (∑ n ∈ Finset.Ico m X, Real.log (((n:ℝ)+1)/(n:ℝ))) =
      Real.log (X:ℝ)-Real.log (m:ℝ) := by
  have he (n : ℕ) (hn : n ∈ Finset.Ico m X) :
      Real.log (((n:ℝ)+1)/(n:ℝ)) =
      Real.log ((n:ℝ)+1)-Real.log (n:ℝ) := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hm.trans_le (Finset.mem_Ico.mp hn).1
    rw [Real.log_div (by positivity) hn'.ne']
  calc
    _ = ∑ n ∈ Finset.Ico m X, (Real.log ((n:ℝ)+1)-Real.log (n:ℝ)) :=
      Finset.sum_congr rfl he
    _ = _ := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Finset.sum_Ico_sub (fun n : ℕ => Real.log (n:ℝ)) hmX)

#print axioms log_step_telescopes
end OPN

namespace OPN
theorem primitive_at_log_cutoff (a : ℕ → ℝ) (X : ℕ) :
    weightPrimitive ((Finset.Icc 1 X).filter Squarefree)
      (fun n => Real.log (n:ℝ)) (squarefreeWeight a) (Real.log (X:ℝ)) =
      ∑ n ∈ Finset.Ico 1 X, sieveSum a n * Real.log (((n:ℝ)+1)/(n:ℝ)) := by
  classical
  let S := (Finset.Icc 1 X).filter Squarefree
  let T := Finset.Ico 1 X
  let l := fun n : ℕ => Real.log (((n:ℝ)+1)/(n:ℝ))
  have he : ∀ p ∈ S, (Real.log (p:ℝ)) ≤ Real.log (X:ℝ) := by
    intro p hp
    have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    apply Real.log_le_log (by exact_mod_cast hi.1)
    exact_mod_cast hi.2
  have hS (p : ℕ) (hp : p ∈ S) : Finset.Ico p X = T.filter (fun n => p ≤ n) := by
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    ext n
    simp only [T,Finset.mem_filter,Finset.mem_Ico]
    omega
  have hT (n : ℕ) (hn : n ∈ T) :
      (Finset.Icc 1 n).filter Squarefree = S.filter (fun p => p ≤ n) := by
    have hX := (Finset.mem_Ico.mp hn).2
    ext p
    simp only [S,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨⟨⟨h1,h2.trans hX.le⟩,h3⟩,h2⟩
    · rintro ⟨⟨⟨h1,_⟩,h3⟩,h2⟩
      exact ⟨⟨h1,h2⟩,h3⟩
  unfold weightPrimitive
  change (∑ p ∈ S, squarefreeWeight a p * max (Real.log (X:ℝ)-Real.log (p:ℝ)) 0) = _
  calc
    _ = ∑ p ∈ S, ∑ n ∈ T, if p ≤ n then squarefreeWeight a p * l n else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      rw [max_eq_left (sub_nonneg.mpr (he p hp)), ← log_step_telescopes hi.1 hi.2,
        hS p hp, Finset.mul_sum, Finset.sum_filter]
    _ = ∑ n ∈ T, ∑ p ∈ S, if p ≤ n then squarefreeWeight a p * l n else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      unfold sieveSum
      rw [hT n hn]

#print axioms primitive_at_log_cutoff
end OPN

namespace OPN
theorem primitive_cutoff_mono (a : ℕ → ℝ) {X U : ℕ} (hX : X ≤ U) (ha : ∀ p, 0 ≤ a p) :
    weightPrimitive ((Finset.Icc 1 X).filter Squarefree)
      (fun n => Real.log (n:ℝ)) (squarefreeWeight a) (Real.log (X:ℝ)) ≤
    weightPrimitive ((Finset.Icc 1 U).filter Squarefree)
      (fun n => Real.log (n:ℝ)) (squarefreeWeight a) (Real.log (X:ℝ)) := by
  classical
  unfold weightPrimitive
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hi,hs⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2.trans hX⟩,hs⟩
  · intro n _ _
    exact mul_nonneg (squarefreeWeight_nonneg a ha n) (le_max_right _ _)

theorem finite_integral_sound (a : ℕ → ℝ) (X D : ℕ) (cert : ℕ → ℝ)
    (hD : 0 < D)
    (hc : ∀ n ∈ Finset.Ico 1 X,
      cert n ≤ (D : ℝ)*sieveSum a n*Real.log (((n:ℝ)+1)/(n:ℝ)))
    {J : ℝ} (hJ : (D : ℝ)*J ≤ ∑ n ∈ Finset.Ico 1 X, cert n) :
    J ≤ weightPrimitive ((Finset.Icc 1 X).filter Squarefree)
      (fun n => Real.log (n:ℝ)) (squarefreeWeight a) (Real.log (X:ℝ)) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < D by exact_mod_cast hD)
  rw [primitive_at_log_cutoff, Finset.mul_sum]
  refine hJ.trans (Finset.sum_le_sum fun n hn => ?_)
  rw [← mul_assoc]
  exact hc n hn

#print axioms finite_integral_sound
end OPN

namespace OPN
/-- A prime-sum deficit checked at the right edge of a prime-free interval
certifies every point in the interval, including a possible jump at the edge. -/
theorem prime_gap_transfer {B : ℝ → ℝ} {x edge d b low : ℝ}
    (hx : 0 < x) (he : x ≤ edge) (hd : 0 ≤ d)
    (hlo : low ≤ B x) (hcheck : d*Real.log edge-b ≤ low) :
    d*Real.log x-b ≤ B x := by
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log hx he) hd
  linarith

#print axioms prime_gap_transfer
end OPN

namespace OPN
/-- The finite-cutoff lower prime estimate and endpoint margin may be
proved with exact rational certificates; here they feed directly into the
all-scales squarefree denominator theorem. -/
theorem squarefree_growth_from_cutoff (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p)
    (X : ℕ) (hX : 0 < X) (v b d J U : ℝ) (hv : Real.log (X:ℝ) ≤ v)
    (hb : 0 < Real.log (X:ℝ)+b) (hd : 0 ≤ d)
    (c : ℕ → ℝ)
    (hc : ∀ t : ℝ, 1 ≤ t → weighted c t = primeWeightLog a ⌊t⌋₊)
    (hsmall : ∀ t : ℝ, 1 ≤ t → t ≤ (X:ℝ) → d*Real.log t-b ≤ weighted c t)
    (hlow : ∀ t ≥ (X:ℝ), d*t ≤ theta c t)
    (hhigh : theta c X ≤ U*X)
    (hcut : d*Real.log (X:ℝ)-b+(U-d) ≤ weighted c X)
    (hJ : J ≤ weightPrimitive ((Finset.Icc 1 X).filter Squarefree)
      (fun n => Real.log (n:ℝ)) (squarefreeWeight a) (Real.log (X:ℝ))) :
    ((1+d)*J/(Real.log (X:ℝ)+b)^(1+d))*(v+b)^d ≤ sieveSum a ⌊Real.exp v⌋₊ := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  apply squarefree_denominator_growth a ha hv hb hd
  · intro z hz
    have he : 1 ≤ Real.exp z := by simpa using Real.exp_le_exp.mpr hz
    have hh := weighted_all_scales c hx hsmall hlow hhigh hcut (Real.exp z) he
    rwa [hc _ he, Real.log_exp] at hh
  · refine hJ.trans (primitive_cutoff_mono a ?_ ha)
    apply (Nat.le_floor_iff (Real.exp_pos v).le).2
    rw [← Real.exp_log hx]
    exact Real.exp_le_exp.mpr hv

#print axioms squarefree_growth_from_cutoff
end OPN

namespace OPN
theorem log_increment_series_general {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (2 : ℝ)*(∑ i ∈ Finset.range k, (1/((2:ℝ)*n+1))^(2*i+1)/((2*i+1:ℕ):ℝ)) ≤
      Real.log (((n:ℝ)+1)/(n:ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let z : ℝ := 1/(2*(n:ℝ)+1)
  have hp : 0 < 2*(n:ℝ)+1 := by linarith
  have h0 : 0 ≤ z := by dsimp [z]; positivity
  have h1 : z < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have h := Real.sum_range_le_log_div h0 h1 k
  have hz : (1+z)/(1-z) = ((n:ℝ)+1)/(n:ℝ) := by
    dsimp [z]
    field_simp [hn'.ne',hp.ne']
    <;> ring
  rw [hz] at h
  have he : (∑ i ∈ Finset.range k, z^(2*i+1) / (2*i+1)) =
    ∑ i ∈ Finset.range k, z^(2*i+1) / ((2*i+1:ℕ):ℝ) := by
    push_cast
    rfl
  rw [he] at h
  exact (show _ ≤ _ by linarith only [h])

#print axioms log_increment_series_general
end OPN

namespace OPN
theorem fixed_integral_terms_lower {n G : ℕ} (hn : 0 < n) (k : ℕ) :
    (↑(∑ i ∈ Finset.range k, 2*G/((2*i+1)*(2*n+1)^(2*i+1))) : ℝ) ≤
      (G:ℝ)*Real.log (((n:ℝ)+1)/(n:ℝ)) := by
  rw [Nat.cast_sum, mul_comm (G:ℝ)]
  calc
    _ ≤ ∑ i ∈ Finset.range k, (G:ℝ) *
      (2*((1:ℝ)/((2:ℝ)*n+1))^(2*i+1)/((2*i+1:ℕ):ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        let l := 2*i+1
        let r := 2*n+1
        have hlt : 0 < l := by dsimp [l]; omega
        have hrt : 0 < r := by dsimp [r]; omega
        have hden : 0 < l*r^l := mul_pos hlt (pow_pos hrt _)
        have hc := Nat.div_mul_le_self (2*G) (l*r^l)
        have hdn : (0:ℝ) < (l:ℝ)*(r:ℝ)^l := by exact_mod_cast hden
        have hh : ((2*G/(l*r^l) : ℕ):ℝ)*((l:ℝ)*(r:ℝ)^l) ≤ 2*(G:ℝ) := by
          exact_mod_cast hc
        have hb := (le_div_iff₀ hdn).mpr hh
        have hr : (r:ℝ) = 2*(n:ℝ)+1 := by dsimp [r]; push_cast; ring
        change ((2*G/(l*r^l) : ℕ):ℝ) ≤ (G:ℝ)*(2*(1/(2*(n:ℝ)+1))^l/(l:ℝ))
        rw [← hr, div_pow, one_pow]
        convert hb using 1 <;> ring
    _ = (2 * ∑ i ∈ Finset.range k, ((1:ℝ)/((2:ℝ)*n+1))^(2*i+1)/((2*i+1:ℕ):ℝ)) * (G:ℝ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (log_increment_series_general hn k) (Nat.cast_nonneg _)

#print axioms fixed_integral_terms_lower
end OPN

namespace OPN
theorem exact_rounded_integral_lower (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p)
    (X D : ℕ) (hD : 0 < D) (G K : ℕ → ℕ)
    (hG : ∀ n ∈ Finset.Ico 1 X, (G n:ℝ) ≤ (D:ℝ)*sieveSum a n)
    {J : ℝ} (hJ : (D : ℝ)*J ≤
      (↑(∑ n ∈ Finset.Ico 1 X, ∑ i ∈ Finset.range (K n),
        2*G n/((2*i+1)*(2*n+1)^(2*i+1))) : ℝ)) :
    J ≤ weightPrimitive ((Finset.Icc 1 X).filter Squarefree)
      (fun n => Real.log (n:ℝ)) (squarefreeWeight a) (Real.log (X:ℝ)) := by
  classical
  let cert := fun n : ℕ => (↑(∑ i ∈ Finset.range (K n),
    2*G n/((2*i+1)*(2*n+1)^(2*i+1))) : ℝ)
  refine finite_integral_sound a X D cert hD ?_ ?_
  · intro n hn
    have hp : 0 < n := (Finset.mem_Ico.mp hn).1
    have hp' : (0:ℝ) < n := by exact_mod_cast hp
    have hlog : 0 ≤ Real.log (((n:ℝ)+1)/(n:ℝ)) :=
      Real.log_nonneg ((le_div_iff₀ hp').mpr (by linarith))
    exact (fixed_integral_terms_lower hp (K n)).trans
      (mul_le_mul_of_nonneg_right (hG n hn) hlog)
  · unfold cert
    rw [← Nat.cast_sum]
    exact hJ

#print axioms exact_rounded_integral_lower
end OPN
