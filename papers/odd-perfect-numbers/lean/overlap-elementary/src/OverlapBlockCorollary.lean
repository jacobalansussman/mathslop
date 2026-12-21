import OverlapTwoPrime
open scoped BigOperators
open ArithmeticFunction OddPerfectDenominators
namespace OverlapElementary
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem radical_product {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hpos : ∀ i ∈ s, 0<b i)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i≠j → (b i).Coprime (b j)) :
    R (∏ i ∈ s, b i) = ∏ i ∈ s, R (b i) := by
  classical
  revert hpos hcop
  induction s using Finset.induction_on with
  | empty => intro _ _; simp [R]
  | @insert a s ha ih =>
    intro hpos hcop
    have hspos : ∀ i∈s,0<b i := fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    have hscop : ∀ i∈s,∀ j∈s,i≠j→(b i).Coprime (b j) :=
      fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hac : (b a).Coprime (∏ i∈s,b i) := Nat.Coprime.prod_right (fun i hi =>
      hcop a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) (by intro he; subst i; exact ha hi))
    rw [Finset.prod_insert ha,radical_mul
      (hpos a (Finset.mem_insert_self _ _)).ne' (Finset.prod_pos hspos).ne' hac,
      ih hspos hscop,Finset.prod_insert ha]

theorem sigma_product {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i≠j → (b i).Coprime (b j)) :
    S (∏ i ∈ s,b i)=∏ i ∈ s,S (b i) :=
  isMultiplicative_sigma.map_prod b s hcop

/-- The page 3 finite-block corollary, now using the proved two-prime theorem. -/
theorem pairs_block_bound {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hpos : ∀ i∈s,0<b i) (hodd : ∀ i∈s,Odd (b i))
    (htwo : ∀ i∈s,(b i).primeFactors.card≤2)
    (hcop : ∀ i∈s,∀ j∈s,i≠j→(b i).Coprime (b j))
    (hE : (∏ i∈s,(D (b i):ℚ))/(D (∏ i∈s,b i):ℚ)≤215443) :
    F (∏ i∈s,b i)≤10^16 :=
  block_bound s b _ rfl (radical_product s b hpos hcop)
    (fun i hi => denominator_pos (hpos i hi))
    (fun i hi => F_le_one (hpos i hi) (hodd i hi) (htwo i hi)) hE

theorem denominator_mul_no_cross {x y : ℕ} (hxy : x.Coprime y)
    (hxt : x.Coprime (S y)) (hys : y.Coprime (S x)) :
    D (x*y)=D x*D y := by
  have hs : S (x*y)=S x*S y := isMultiplicative_sigma.map_mul_of_coprime hxy
  have hg : Nat.gcd (x*y) (S x*S y)=Nat.gcd x (S x)*Nat.gcd y (S y) := by
    simpa only [mul_comm (S y) (S x)] using cross_gcd hxt hys
  rw [D,hs,hg]
  exact Nat.mul_div_mul_comm (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)

theorem denominator_product_no_cross {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hcop : ∀ i∈s,∀ j∈s,i≠j→(b i).Coprime (b j))
    (hcross : ∀ i∈s,∀ j∈s,i≠j→(b i).Coprime (S (b j))) :
    D (∏ i∈s,b i)=∏ i∈s,D (b i) := by
  classical
  revert hcop hcross
  induction s using Finset.induction_on with
  | empty => intro _ _; norm_num [D,S,ArithmeticFunction.sigma_one_apply]
  | @insert a s ha ih =>
    intro hcop hcross
    have hscop : ∀ i∈s,∀ j∈s,i≠j→(b i).Coprime (b j) :=
      fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hscross : ∀ i∈s,∀ j∈s,i≠j→(b i).Coprime (S (b j)) :=
      fun i hi j hj hij => hcross i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hac : (b a).Coprime (∏ i∈s,b i) := Nat.Coprime.prod_right (fun i hi =>
      hcop a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) (by intro he; subst i; exact ha hi))
    have hleft : (b a).Coprime (S (∏ i∈s,b i)) := by
      rw [sigma_product s b hscop]
      exact Nat.Coprime.prod_right (fun i hi => hcross a (Finset.mem_insert_self _ _)
        i (Finset.mem_insert_of_mem hi) (by intro he; subst i; exact ha hi))
    have hright : (∏ i∈s,b i).Coprime (S (b a)) := Nat.Coprime.prod_left (fun i hi =>
      hcross i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self _ _) (by intro he; subst i; exact ha hi))
    rw [Finset.prod_insert ha,denominator_mul_no_cross hac hleft hright,
      ih hscop hscross,Finset.prod_insert ha]

theorem pairs_no_cross_bound {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hpos : ∀ i∈s,0<b i) (hodd : ∀ i∈s,Odd (b i))
    (htwo : ∀ i∈s,(b i).primeFactors.card≤2)
    (hcop : ∀ i∈s,∀ j∈s,i≠j→(b i).Coprime (b j))
    (hcross : ∀ i∈s,∀ j∈s,i≠j→(b i).Coprime (S (b j))) :
    F (∏ i∈s,b i)≤1 := by
  have hd : ∀ i∈s,0<D (b i) := fun i hi => denominator_pos (hpos i hi)
  have he : (∏ i∈s,(D (b i):ℚ))/(D (∏ i∈s,b i):ℚ)=1 := by
    rw [denominator_product_no_cross s b hcop hcross,Nat.cast_prod]
    exact div_self (Finset.prod_pos (fun i hi => (Nat.cast_pos.mpr (hd i hi) : (0:ℚ)<_))).ne'
  rw [block_identity s b _ rfl (radical_product s b hpos hcop) hd,he]
  simp only [one_pow,one_mul]
  exact Finset.prod_le_one₀ (fun i _ => by unfold F; positivity)
    (fun i hi => F_le_one (hpos i hi) (hodd i hi) (htwo i hi))

#print axioms pairs_block_bound
#print axioms denominator_product_no_cross
#print axioms pairs_no_cross_bound

/-- Literal prime-overlap formulation of the no-cross-cancellation corollary. -/
theorem pairs_no_shared_prime_bound {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hpos : ∀ i∈s,0<b i) (hodd : ∀ i∈s,Odd (b i))
    (htwo : ∀ i∈s,(b i).primeFactors.card≤2)
    (hcop : ∀ i∈s,∀ j∈s,i≠j→(b i).Coprime (b j))
    (hcross : ∀ i∈s,∀ j∈s,i≠j→∀ p : ℕ,p.Prime→p∣b i→¬p∣S (b j)) :
    F (∏ i∈s,b i)≤1 := by
  apply pairs_no_cross_bound s b hpos hodd htwo hcop
  intro i hi j hj hij
  by_contra hn
  obtain ⟨p,hp,hpi,hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact hcross i hi j hj hij p hp hpi hpj
#print axioms pairs_no_shared_prime_bound


theorem rational_product_denominator_dvd {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (∏ i∈s,f i).den ∣ ∏ i∈s,(f i).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha]
    exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul_left (f a).den ih)

theorem denominator_product_dvd {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hpos : ∀ i∈s,0<b i)
    (hcop : ∀ i∈s,∀ j∈s,i≠j→(b i).Coprime (b j)) :
    D (∏ i∈s,b i) ∣ ∏ i∈s,D (b i) := by
  have hratio : (S (∏ i∈s,b i):ℚ)/(∏ i∈s,b i:ℕ) = ∏ i∈s,(S (b i):ℚ)/(b i:ℚ) := by
    rw [sigma_product s b hcop]
    simp only [Nat.cast_prod,Finset.prod_div_distrib]
  rw [← denominator_as_rat (Finset.prod_pos hpos).ne',hratio]
  have hh := rational_product_denominator_dvd s (fun i => (S (b i):ℚ)/(b i:ℚ))
  convert hh using 1
  apply Finset.prod_congr rfl
  intro i hi
  exact (denominator_as_rat (hpos i hi).ne').symm

theorem block_factor_is_natural {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hpos : ∀ i∈s,0<b i)
    (hcop : ∀ i∈s,∀ j∈s,i≠j→(b i).Coprime (b j)) :
    ∃ E : ℕ, (∏ i∈s,(D (b i):ℚ))/(D (∏ i∈s,b i):ℚ)=E := by
  obtain ⟨E,hE⟩ := denominator_product_dvd s b hpos hcop
  refine ⟨E,?_⟩
  have hd : (0:ℚ)<D (∏ i∈s,b i) := Nat.cast_pos.mpr (denominator_pos (Finset.prod_pos hpos))
  rw [← Nat.cast_prod,hE,Nat.cast_mul]
  field_simp
#print axioms block_factor_is_natural

end OverlapElementary
