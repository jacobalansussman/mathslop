import Abundancy

open MeasureTheory Set
namespace OPN

/-- Product retention applied to the sieve upper bound, retaining its true
interval length and isolating the contribution of the exceptional loss. -/
theorem sieve_count_after_retention
    {P u x y A K L full modified shape : ℝ}
    (hy : 1 ≤ y) (hL₀ : 0 ≤ L) (hL : L < 1)
    (hshape : 0 < shape) (hK : 0 < K)
    (hpos : 0 ≤ A*x-y+1)
    (hfull : shape/K ≤ full)
    (hret : (1-L)*full ≤ modified)
    (hcount : P ≤ 5*u + (A*x-y+1)/modified) :
    P ≤ 5*u + (K/shape)*(A*x-(y-1)) +
      (K/shape)*(L/(1-L)*(A*x)) := by
  have hbase : 0 < (1-L)*(shape/K) :=
    mul_pos (by linarith) (div_pos hshape hK)
  have hm : (1-L)*(shape/K) ≤ modified :=
    (mul_le_mul_of_nonneg_left hfull (by linarith)).trans hret
  have hdiv := div_le_div_of_nonneg_left hpos hbase hm
  have hsplit := length_loss_split (A := A) (t := x) hy hL₀ hL
  have hmul := mul_le_mul_of_nonneg_left hsplit (div_nonneg hK.le hshape.le)
  have he : (A*x-y+1)/((1-L)*(shape/K)) =
      (K/shape)*((A*x-y+1)/(1-L)) := by
    field_simp [hK.ne', hshape.ne', show 1-L ≠ 0 by linarith]
  rw [he] at hdiv
  linarith only [hcount,hdiv,hmul]

#print axioms sieve_count_after_retention
/-- Compose the actual interval-length sieve estimate with the three
separate integral estimates. This does not assume a bound on log 2. -/
theorem integrate_restricted_count {Y : ℝ}
    (s : Finset ℕ) (hy : 0 < Y) (hmin : ∀ p ∈ s, Y ≤ (p : ℝ))
    {baseline loss saving : ℝ → ℝ}
    (hb : IntegrableOn baseline (Ioi Y)) (hl : IntegrableOn loss (Ioi Y))
    (hs : IntegrableOn saving (Ioi Y))
    (hcount : ∀ t ∈ Ioi Y,
      (∑ p ∈ s, (Ioi (p : ℝ)).indicator (fun x : ℝ => (x ^ 2)⁻¹) t) ≤
        baseline t + loss t - saving t)
    {B L C : ℝ} (hB : (∫ t in Ioi Y, baseline t) ≤ B)
    (hL : (∫ t in Ioi Y, loss t) ≤ L)
    (hC : C ≤ ∫ t in Ioi Y, saving t) :
    (∑ p ∈ s, (p : ℝ)⁻¹) ≤ B+L-C := by
  have hh := reciprocal_le_integral_envelope s hy hmin
    (fun t => baseline t + loss t - saving t) ((hb.add hl).sub hs) hcount
  have he : (∫ t in Ioi Y, baseline t + loss t - saving t) =
      (∫ t in Ioi Y, baseline t) + (∫ t in Ioi Y, loss t) - (∫ t in Ioi Y, saving t) := by
    calc
      _ = (∫ t in Ioi Y, baseline t + loss t) - (∫ t in Ioi Y, saving t) :=
        integral_sub (hb.add hl) hs
      _ = _ := by rw [integral_add hb hl]
  rw [he] at hh
  linarith only [hh,hB,hL,hC]

#print axioms integrate_restricted_count

end OPN

