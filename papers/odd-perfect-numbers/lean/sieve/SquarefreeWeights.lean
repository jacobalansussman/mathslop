import Mathlib.Algebra.Order.Floor.Semifield
import Denominator
import Mathlib.Data.Nat.Squarefree

namespace OPN

noncomputable def squarefreeWeight (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Squarefree n then ∏ p ∈ n.primeFactors, a p else 0

theorem squarefreeWeight_nonneg (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) (n : ℕ) :
    0 ≤ squarefreeWeight a n := by
  classical
  unfold squarefreeWeight
  split_ifs
  · exact Finset.prod_nonneg (fun p _ => ha p)
  · exact le_rfl

/-- Removing a prime from a squarefree integer removes exactly its local
sieve weight. -/
theorem squarefreeWeight_mul_prime (a : ℕ → ℝ) {p n : ℕ}
    (hp : p.Prime) (hn : Squarefree n) (hpn : ¬ p ∣ n) :
    squarefreeWeight a (p*n) = a p * squarefreeWeight a n := by
  have hc : p.Coprime n := hp.coprime_iff_not_dvd.mpr hpn
  have hs : Squarefree (p*n) := (Nat.squarefree_mul hc).mpr ⟨hp.squarefree, hn⟩
  rw [squarefreeWeight, if_pos hs, squarefreeWeight, if_pos hn,
    Nat.primeFactors_mul hp.ne_zero hn.ne_zero, hp.primeFactors]
  rw [Finset.singleton_union]
  exact Finset.prod_insert (fun h => hpn (Nat.dvd_of_mem_primeFactors h))

#print axioms squarefreeWeight_mul_prime
noncomputable def sieveSum (a : ℕ → ℝ) (u : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 u).filter Squarefree, squarefreeWeight a n

noncomputable def sieveOmit (a : ℕ → ℝ) (p u : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 u).filter (fun n => Squarefree n ∧ ¬ p ∣ n),
    squarefreeWeight a n

theorem sieveOmit_mono (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) (p : ℕ)
    {u v : ℕ} (h : u ≤ v) : sieveOmit a p u ≤ sieveOmit a p v := by
  classical
  unfold sieveOmit
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn,hs⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2.trans h⟩,hs⟩
  · exact fun n _ _ => squarefreeWeight_nonneg a ha n

/-- Exact denominator split, including the truncated cutoff u/p. -/
theorem sieve_split (a : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (u : ℕ) :
    sieveSum a u = sieveOmit a p u + a p*sieveOmit a p (u/p) := by
  classical
  let T := (Finset.Icc 1 u).filter (fun n => Squarefree n ∧ p ∣ n)
  let S := (Finset.Icc 1 (u/p)).filter (fun n => Squarefree n ∧ ¬p ∣ n)
  let R := (Finset.Icc 1 u).filter (fun n => Squarefree n ∧ ¬p ∣ n)
  have hu : R ∪ T = (Finset.Icc 1 u).filter Squarefree := by
    ext n
    simp only [R,T,Finset.mem_filter,Finset.mem_union]
    tauto
  have hd : Disjoint R T := by
    rw [Finset.disjoint_left]
    intro n hn hnt
    exact (Finset.mem_filter.mp hn).2.2 (Finset.mem_filter.mp hnt).2.2
  have he : (∑ n ∈ S, a p * squarefreeWeight a n) = ∑ n ∈ T, squarefreeWeight a n := by
    apply Finset.sum_bij' (fun n _ => p*n) (fun n _ => n/p)
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hi,hs,hdvd⟩
      rcases Finset.mem_Icc.mp hi with ⟨h1,h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,?_,dvd_mul_right p n⟩
      · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero (by omega))
      · exact (mul_comm n p) ▸ (Nat.le_div_iff_mul_le hp.pos).mp h2
      · exact (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hdvd)).mpr ⟨hp.squarefree,hs⟩
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hi,hs,hdvd⟩
      rcases Finset.mem_Icc.mp hi with ⟨h1,h2⟩
      have hx : p*(n/p) = n := by rw [mul_comm, Nat.div_mul_cancel hdvd]
      have hss : Squarefree (p*(n/p)) := by rwa [hx]
      have hcp := Nat.coprime_of_squarefree_mul hss
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,Nat.div_le_div_right h2⟩,
        (Nat.squarefree_mul hcp).mp hss |>.2, hp.coprime_iff_not_dvd.mp hcp⟩
      · apply Nat.one_le_iff_ne_zero.mpr
        intro hz
        rw [hz, mul_zero] at hx
        omega
    · intro n _
      exact Nat.mul_div_cancel_left n hp.pos
    · intro n hn
      rw [mul_comm, Nat.div_mul_cancel (Finset.mem_filter.mp hn).2.2]
    · intro n hn
      exact (squarefreeWeight_mul_prime a hp (Finset.mem_filter.mp hn).2.1
        (Finset.mem_filter.mp hn).2.2).symm
  unfold sieveSum sieveOmit
  rw [← hu, Finset.sum_union hd]
  change _ = (∑ n ∈ R, squarefreeWeight a n) + a p*(∑ n ∈ S, squarefreeWeight a n)
  rw [Finset.mul_sum, he]

#print axioms sieve_split

theorem sieve_omit_lower (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) {p : ℕ}
    (hp : p.Prime) (u : ℕ) :
    sieveSum a u ≤ (1+a p)*sieveOmit a p u := by
  rw [sieve_split a hp u]
  have h := mul_le_mul_of_nonneg_left
    (sieveOmit_mono a ha p (Nat.div_le_self u p)) (ha p)
  nlinarith only [h]

/-- A weight update at p leaves the part omitting p unchanged. -/
theorem sieveOmit_update (a : ℕ → ℝ) (p u : ℕ) (w : ℝ) :
    sieveOmit (Function.update a p w) p u = sieveOmit a p u := by
  classical
  unfold sieveOmit
  apply Finset.sum_congr rfl
  intro n hn
  rcases (Finset.mem_filter.mp hn).2 with ⟨hs,hp⟩
  simp only [squarefreeWeight, if_pos hs]
  apply Finset.prod_congr rfl
  intro r hr
  rw [Function.update_of_ne]
  intro he
  subst r
  exact hp (Nat.dvd_of_mem_primeFactors hr)

theorem sieve_weight_update (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) {p : ℕ}
    (hp : p.Prime) (u : ℕ) (w : ℝ) (hw : 0 ≤ w) (hle : w ≤ a p) :
    ((1+w)/(1+a p))*sieveSum a u ≤ sieveSum (Function.update a p w) u := by
  rw [sieve_split a hp u, sieve_split (Function.update a p w) hp u,
    sieveOmit_update, sieveOmit_update, Function.update_self]
  apply retain_local_weight
  · exact Finset.sum_nonneg fun n _ => squarefreeWeight_nonneg a ha n
  · exact sieveOmit_mono a ha p (Nat.div_le_self u p)
  · exact hw
  · exact hle

#print axioms sieve_omit_lower
#print axioms sieve_weight_update

/-- A squarefree logarithmic moment decomposes over its prime factors. -/
theorem log_squarefree (n : ℕ) (hn : Squarefree n) :
    Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : n.factorization p=1 :=
    Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors h)
      (Nat.dvd_of_mem_primeFactors h)
  have hz : (∏ p ∈ n.primeFactors, (p : ℝ)^n.factorization p) = (n : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne_zero).symm
  rw [← hz, Real.log_prod (fun p h => pow_ne_zero _ (by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero))]
  apply Finset.sum_congr rfl
  intro p h
  rw [hp p h, pow_one]

theorem sieve_moment_expand (a : ℕ → ℝ) (u : ℕ) :
    (∑ n ∈ (Finset.Icc 1 u).filter Squarefree, squarefreeWeight a n * Real.log (n:ℝ)) =
      ∑ n ∈ (Finset.Icc 1 u).filter Squarefree,
        ∑ p ∈ n.primeFactors, squarefreeWeight a n * Real.log (p:ℝ) := by
  classical
  apply Finset.sum_congr rfl
  intro n hn
  rw [log_squarefree n (Finset.mem_filter.mp hn).2, Finset.mul_sum]

#print axioms sieve_moment_expand

theorem sieve_moment_swap (a : ℕ → ℝ) (u : ℕ) :
    (∑ n ∈ (Finset.Icc 1 u).filter Squarefree, squarefreeWeight a n * Real.log (n:ℝ)) =
      ∑ p ∈ (Finset.Icc 1 u).filter Nat.Prime,
        ∑ n ∈ (Finset.Icc 1 u).filter (fun n => Squarefree n ∧ p ∣ n),
          squarefreeWeight a n * Real.log (p:ℝ) := by
  classical
  let S := (Finset.Icc 1 u).filter Squarefree
  let R := (Finset.Icc 1 u).filter Nat.Prime
  rw [sieve_moment_expand]
  change (∑ n ∈ S, ∑ p ∈ n.primeFactors, squarefreeWeight a n * Real.log (p:ℝ)) = _
  have he : ∀ n ∈ S, n.primeFactors = R.filter (fun p => p ∣ n) := by
    intro n hn
    have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    ext p
    simp only [R, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hd, hz⟩
      exact ⟨⟨⟨hp.one_lt.le, (Nat.le_of_dvd (by omega) hd).trans hi.2⟩, hp⟩, hd⟩
    · rintro ⟨⟨_,hp⟩,hd⟩
      exact ⟨hp,hd,by omega⟩
  calc
    _ = ∑ n ∈ S, ∑ p ∈ R, if p ∣ n then squarefreeWeight a n * Real.log (p:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [he n hn, Finset.sum_filter]
    _ = ∑ p ∈ R, ∑ n ∈ S, if p ∣ n then squarefreeWeight a n * Real.log (p:ℝ) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simp only [S, Finset.filter_filter]

#print axioms sieve_moment_swap
/-- The multiples-of-p part of the denominator, as an independent identity. -/
theorem sieve_multiples (a : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (u : ℕ) :
    (∑ n ∈ (Finset.Icc 1 u).filter (fun n => Squarefree n ∧ p ∣ n),
      squarefreeWeight a n) = a p*sieveOmit a p (u/p) := by
  classical
  let T := (Finset.Icc 1 u).filter (fun n => Squarefree n ∧ p ∣ n)
  let R := (Finset.Icc 1 u).filter (fun n => Squarefree n ∧ ¬p ∣ n)
  have hu : R ∪ T = (Finset.Icc 1 u).filter Squarefree := by
    ext n
    simp only [R,T,Finset.mem_filter,Finset.mem_union]
    tauto
  have hd : Disjoint R T := by
    rw [Finset.disjoint_left]
    intro n hn hnt
    exact (Finset.mem_filter.mp hn).2.2 (Finset.mem_filter.mp hnt).2.2
  have hh := sieve_split a hp u
  unfold sieveSum at hh
  rw [← hu, Finset.sum_union hd] at hh
  change sieveOmit a p u + (∑ n ∈ T, squarefreeWeight a n) = _ at hh
  exact add_left_cancel hh

theorem sieve_moment_by_prime (a : ℕ → ℝ) (u : ℕ) :
    (∑ n ∈ (Finset.Icc 1 u).filter Squarefree, squarefreeWeight a n * Real.log (n:ℝ)) =
      ∑ p ∈ (Finset.Icc 1 u).filter Nat.Prime, (a p * Real.log (p:ℝ)) * sieveOmit a p (u/p) := by
  classical
  rw [sieve_moment_swap]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.sum_mul, sieve_multiples a (Finset.mem_filter.mp hp).2]
  ring

theorem sieve_moment_lower (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) (u : ℕ) :
    (∑ p ∈ (Finset.Icc 1 u).filter Nat.Prime,
      (a p/(1+a p) * Real.log (p:ℝ)) * sieveSum a (u/p)) ≤
    ∑ n ∈ (Finset.Icc 1 u).filter Squarefree, squarefreeWeight a n * Real.log (n:ℝ) := by
  classical
  rw [sieve_moment_by_prime]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2
  have hpos : 0 < 1+a p := by linarith [ha p]
  have hh := (div_le_iff₀ hpos).mpr (by
    simpa [mul_comm] using sieve_omit_lower a ha hprime (u/p))
  have hl : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
  have hm := mul_le_mul_of_nonneg_left hh (mul_nonneg (ha p) hl)
  convert hm using 1
  ring

#print axioms sieve_moment_lower

noncomputable def primeWeightLog (a : ℕ → ℝ) (u : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 u).filter Nat.Prime, (a p/(1+a p))*Real.log (p:ℝ)

theorem sieve_moment_reindexed (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) (u : ℕ) :
    (∑ n ∈ (Finset.Icc 1 u).filter Squarefree,
      squarefreeWeight a n * primeWeightLog a (u/n)) ≤
    ∑ n ∈ (Finset.Icc 1 u).filter Squarefree, squarefreeWeight a n * Real.log (n:ℝ) := by
  classical
  let S := (Finset.Icc 1 u).filter Squarefree
  let R := (Finset.Icc 1 u).filter Nat.Prime
  let l := fun p : ℕ => (a p/(1+a p))*Real.log (p:ℝ)
  have hn (n : ℕ) : (Finset.Icc 1 (u/n)).filter Nat.Prime = R.filter (fun p => p ≤ u/n) := by
    ext p
    simp only [R, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨⟨⟨h1,h2.trans (Nat.div_le_self u n)⟩,h3⟩,h2⟩
    · rintro ⟨⟨⟨h1,_⟩,h3⟩,h2⟩
      exact ⟨⟨h1,h2⟩,h3⟩
  have hp (p : ℕ) : (Finset.Icc 1 (u/p)).filter Squarefree = S.filter (fun n => n ≤ u/p) := by
    ext n
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨⟨⟨h1,h2.trans (Nat.div_le_self u p)⟩,h3⟩,h2⟩
    · rintro ⟨⟨⟨h1,_⟩,h3⟩,h2⟩
      exact ⟨⟨h1,h2⟩,h3⟩
  apply le_trans _ (sieve_moment_lower a ha u)
  apply le_of_eq
  change (∑ n ∈ S, squarefreeWeight a n * primeWeightLog a (u/n)) =
    ∑ p ∈ R, l p * sieveSum a (u/p)
  simp only [primeWeightLog, sieveSum, hn, hp, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp'
  apply Finset.sum_congr rfl
  intro n hn'
  have hP : 0 < p := (Finset.mem_filter.mp hp').2.pos
  have hN : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn').1).1
  have he : p ≤ u/n ↔ n ≤ u/p := by
    rw [Nat.le_div_iff_mul_le hN, Nat.le_div_iff_mul_le hP, mul_comm p n]
  simp only [he, mul_ite, mul_zero]
  split_ifs
  · change squarefreeWeight a n * l p = l p * squarefreeWeight a n
    exact mul_comm _ _
  · rfl

#print axioms sieve_moment_reindexed

theorem weightSum_log_squarefree (a : ℕ → ℝ) (U : ℕ) {x : ℝ}
    (hU : ⌊Real.exp x⌋₊ ≤ U) :
    weightSum ((Finset.Icc 1 U).filter Squarefree) (fun n => Real.log (n:ℝ))
      (squarefreeWeight a) x = sieveSum a ⌊Real.exp x⌋₊ := by
  classical
  unfold weightSum sieveSum
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1,h2⟩,hs⟩,hl⟩
    have hn : (0:ℝ) < n := by exact_mod_cast h1
    have he : (n:ℝ) ≤ Real.exp x := by
      rw [← Real.log_le_log_iff hn (Real.exp_pos _), Real.log_exp]
      exact hl
    exact ⟨⟨h1,(Nat.le_floor_iff (Real.exp_pos x).le).mpr he⟩,hs⟩
  · rintro ⟨⟨h1,h2⟩,hs⟩
    have hn : (0:ℝ) < n := by exact_mod_cast h1
    refine ⟨⟨⟨h1,h2.trans hU⟩,hs⟩,?_⟩
    rw [← Real.log_exp x]
    exact Real.log_le_log hn ((Nat.le_floor_iff (Real.exp_pos x).le).mp h2)

#print axioms weightSum_log_squarefree
theorem squarefree_denominator_growth (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p)
    {z v b d J : ℝ} (hzv : z ≤ v) (hzb : 0 < z+b) (hd : 0 ≤ d)
    (hB : ∀ x : ℝ, 0 ≤ x → d*x-b ≤ primeWeightLog a ⌊Real.exp x⌋₊)
    (hJ : J ≤ weightPrimitive ((Finset.Icc 1 ⌊Real.exp v⌋₊).filter Squarefree)
      (fun n => Real.log (n:ℝ)) (squarefreeWeight a) z) :
    ((1+d)*J/(z+b)^(1+d))*(v+b)^d ≤ sieveSum a ⌊Real.exp v⌋₊ := by
  classical
  let U := ⌊Real.exp v⌋₊
  let S := (Finset.Icc 1 U).filter Squarefree
  let B := fun x : ℝ => primeWeightLog a ⌊Real.exp x⌋₊
  rw [← weightSum_log_squarefree a U le_rfl]
  refine denominator_from_prime_moment S (fun n => Real.log (n:ℝ)) (squarefreeWeight a)
    B hzv hzb hd (fun n _ => squarefreeWeight_nonneg a ha n) hB hJ ?_
  intro x hx
  let u := ⌊Real.exp x⌋₊
  have hu : u ≤ U := Nat.floor_le_floor (Real.exp_le_exp.mpr hx.2)
  have he : S.filter (fun n : ℕ => Real.log (n:ℝ) ≤ x) =
      (Finset.Icc 1 u).filter Squarefree := by
    ext n
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,hs⟩,hl⟩
      have hn : (0:ℝ) < n := by exact_mod_cast h1
      have he : (n:ℝ) ≤ Real.exp x := by
        rw [← Real.log_le_log_iff hn (Real.exp_pos _), Real.log_exp]
        exact hl
      exact ⟨⟨h1,(Nat.le_floor_iff (Real.exp_pos x).le).mpr he⟩,hs⟩
    · rintro ⟨⟨h1,h2⟩,hs⟩
      have hn : (0:ℝ) < n := by exact_mod_cast h1
      refine ⟨⟨⟨h1,h2.trans hu⟩,hs⟩,?_⟩
      rw [← Real.log_exp x]
      exact Real.log_le_log hn ((Nat.le_floor_iff (Real.exp_pos x).le).mp h2)
  rw [← Finset.sum_filter, ← Finset.sum_filter, he]
  refine le_trans ?_ (sieve_moment_reindexed a ha u)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : (0:ℝ) < n := by
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hf : ⌊Real.exp (x - Real.log (n:ℝ))⌋₊ = u/n := by
    rw [Real.exp_sub, Real.exp_log hn']
    exact Nat.floor_div_natCast (Real.exp x) n
  change squarefreeWeight a n * primeWeightLog a ⌊Real.exp (x - Real.log (n:ℝ))⌋₊ =
    squarefreeWeight a n * primeWeightLog a (u/n)
  rw [hf]

#print axioms squarefree_denominator_growth
end OPN

