import OddPerfectConditional
open scoped BigOperators
open OddPerfectDenominators
namespace OverlapElementary
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
def F (m : ℕ) : ℚ := (m:ℚ)/((R m:ℚ)*(D m:ℚ)^3)

/-- Exact block identity, with multiplicativity of m and R supplied explicitly. -/
theorem block_identity {ι : Type*} (s : Finset ι) (b : ι → ℕ) (m : ℕ)
    (hm : m = ∏ i ∈ s, b i) (hR : R m = ∏ i ∈ s, R (b i))
    (hD : ∀ i ∈ s, 0<D (b i)) :
    F m = ((∏ i ∈ s, (D (b i):ℚ))/(D m:ℚ))^3 * ∏ i ∈ s, F (b i) := by
  have hp : (∏ i ∈ s, (D (b i):ℚ)) ≠ 0 := by
    exact (Finset.prod_pos (fun i hi => (Nat.cast_pos.mpr (hD i hi) : (0:ℚ)<_))).ne'
  simp only [F, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
  rw [hR]
  nth_rw 1 [hm]
  push_cast
  field_simp
  <;> ring

/-- The useful numeric block corollary once the local block bounds are available. -/
theorem block_bound {ι : Type*} (s : Finset ι) (b : ι → ℕ) (m : ℕ)
    (hm : m = ∏ i ∈ s, b i) (hR : R m = ∏ i ∈ s, R (b i))
    (hD : ∀ i ∈ s, 0<D (b i))
    (hlocal : ∀ i ∈ s, F (b i) ≤ 1)
    (hE : (∏ i ∈ s, (D (b i):ℚ))/(D m:ℚ) ≤ 215443) :
    F m ≤ 10^16 := by
  have hprod : ∏ i ∈ s, F (b i) ≤ 1 := by
    exact Finset.prod_le_one₀ (fun i _ => by unfold F; positivity) hlocal
  have hEnonneg : 0 ≤ (∏ i ∈ s, (D (b i):ℚ))/(D m:ℚ) := by positivity
  rw [block_identity s b m hm hR hD]
  have hp := mul_le_mul_of_nonneg_left hprod (pow_nonneg hEnonneg 3)
  have he := pow_le_pow_left₀ hEnonneg hE 3
  have hc : (215443:ℚ)^3 ≤ 10^16 := by norm_num
  simp only [mul_one] at hp
  exact hp.trans (he.trans hc)

#print axioms block_identity
#print axioms block_bound
end OverlapElementary
