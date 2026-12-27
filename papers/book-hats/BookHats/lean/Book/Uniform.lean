import Book.Majorant

/-! Building the majorant at all admissible sizes. -/
namespace Book.Iso
noncomputable section

theorem gap_two (d : ℕ) (hd : 2 ≤ d) :
    d*d^d+2*d^d ≤ d*V d d 2 := by
  have h (i : ℕ) (hi : i < d) : d*V d d (i+1) = (d+1)*V d d i := by
    cases d with
    | zero => omega
    | succ d => rw [Vhi,Vlo (show i ≤ d by omega)];ring
  have h1 := h 0 (by omega)
  rw [Vzero] at h1
  have h2 := h 1 (by omega)
  have h3 := (Vrange (show 0 < d by omega) (show 1 ≤ d by omega)).1
  linarith only [h1,h2,h3]

theorem end_volume (d : ℕ) (hd : 1 ≤ d) :
    V d d (d-1)+(d+1)^(d-1)=(d+1)^d := by
  obtain _|d := d
  · omega
  rw [Nat.add_sub_cancel,Vlo le_rfl,Vlast,← Nat.succ_mul,← pow_succ']

theorem frame (d : ℕ) (hd : 6 ≤ d) (m : ℕ) (hm : InRange (d+1) m) :
    Nonempty (Frame d (proj d) (proj (d+1)) m) := by
  let A : ℝ := ((d^d:ℕ):ℝ)
  let v : ℝ := (((d+1)^d:ℕ):ℝ)
  let D : ℝ := (((d+1)^(d-1):ℕ):ℝ)
  let K : ℝ := (((d+1)^(d+1):ℕ):ℝ)
  let a := (m:ℝ)-K
  have dd : (6:ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0:ℝ) < d := by linarith
  have Dp : 0 < D := by unfold D;positivity
  have hV : v = ((d:ℝ)+1)*D := by
    unfold v D
    exact_mod_cast (show (d+1)^d=(d+1)*(d+1)^(d-1) by
      rw [← pow_succ',Nat.sub_add_cancel (by omega)])
  have hK : K = ((d:ℝ)+1)*v := by
    unfold K v
    exact_mod_cast pow_succ' (d+1) d
  have h7 : 7*D ≤ v := by nlinarith only [hV, mul_le_mul_of_nonneg_right dd Dp.le]
  have lo : 4*v < 11*A := by unfold v A; exact_mod_cast lower_scale d hd
  have hi : 117649*A ≤ 46656*v := by unfold v A; exact_mod_cast upper_scale d hd
  have hM : A ≤ (M d:ℝ) := by unfold A; exact_mod_cast (M_gt d (by omega)).le
  have de : M d=d^d+M (d-1) := by cases d with
    | zero => omega
    | succ n => rfl
  have hsmall : 24*(a-A) ≤ 5*D := by
    have h1 : m ≤ (d+1)^(d+1)+d^d+(M (d-1)+(d+1)^2) := by
      have h := hm.2
      unfold C at h
      rw [M,de] at h
      omega
    have h2 : 24*(M (d-1)+(d+1)^2) ≤ 5*(d+1)^(d-1) := shift_scale d hd
    have hh : 24*m ≤ 24*((d+1)^(d+1)+d^d)+5*(d+1)^(d-1) := by omega
    have ht : 24*(m:ℝ) ≤ 24*(K+A)+5*D := by unfold K A D; exact_mod_cast hh
    unfold a
    linarith only [ht]
  have hlarge : A ≤ a := by
    have hc : K + (M d:ℝ) ≤ m := by
      have hh := hm.1
      rw [M] at hh;unfold K;exact_mod_cast hh
    unfold a;linarith only [hc,hM]
  have hu : 7*a ≤ 3*v := by linarith only [hsmall,h7,hi,Dp]
  have hf : a+D/2 ≤ (V d d 2:ℝ) := by
    have h1 : (d:ℝ)*A+2*A ≤ (d:ℝ)*(V d d 2:ℝ) := by unfold A;exact_mod_cast gap_two d (by omega)
    have h2 : 17*((d:ℝ)*D) < 48*A := by linarith only [lo,hV,Dp,h7]
    apply le_of_mul_le_mul_left _ dp
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hsmall dp.le]
  let G := fun x => poly d x / (d:ℝ)
  have hscale : (m:ℝ) = K+a := by unfold a;ring
  refine ⟨⟨G,A,v,a,D/2,(d:ℝ)+1,by positivity,by positivity,?_,?_,hM,hlarge,?_,hscale,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [show d+1-2=d-1 by omega];change D/2 < D;linarith
  · linarith only [lo,h7,Dp]
  · linarith only [hsmall]
  · linarith only [hscale,hK,hV,hu,h7]
  · linarith only [hu,h7,Dp]
  · simpa only [G,smul_eq_mul,div_eq_mul_inv,mul_comm] using
      (convex_poly d A v).smul (inv_nonneg.mpr dp.le)
  · intro x _ hx
    exact div_nonpos_of_nonpos_of_nonneg (poly_first (by omega) hx) dp.le
  · intro x hl hr
    have hs := poly_second (show 2 ≤ d by omega) hl (hr.trans hf)
    have h1 : 12*(x-A) ≤ 17*(D/2) := by linarith only [hr,hsmall]
    have h2 : 3*((d:ℝ)+2) ≤ 4*d := by linarith
    change poly d x ≤ ((d:ℝ)+2)*(x-A) at hs
    unfold G
    rw [← mul_div_assoc,div_le_iff₀ dp]
    linarith only [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_left h1 dp.le,hs]
  · have h1 : (V d d (d-1):ℝ)+D=v := by unfold v D;exact_mod_cast end_volume d (by omega)
    have h2 := poly_last (show 1 ≤ d by omega) (x:=v-D/2) (by linarith only [h1,Dp])
      (by change v-D/2 ≤ v;linarith)
    change poly d (v-D/2) ≤ (d:ℝ)*(2*(v-D/2)-v) at h2
    unfold G
    rw [div_le_iff₀ dp]
    linarith only [h2]
  · intro x hx hy
    unfold G
    rw [div_le_iff₀ dp,mul_comm x]
    exact poly_chord (by omega) hx hy
  · intro x hx
    unfold G
    rw [le_div_iff₀ dp]
    have h := face_bound (d:=d) (t:=x) (by omega) (by unfold v at hx; exact_mod_cast hx)
    linarith only [h]
  · intro n z hl hr hn
    have h := tail_bound (d:=d) (n:=n) (z:=z) (by omega) hl hr hn
    change _ ≤ poly d z - (d:ℝ)*v at h
    unfold G
    rw [le_sub_iff_add_le, le_div_iff₀ dp]
    linarith only [h]

theorem uniform : UniformFacts := ⟨ordinary,frame⟩
end
end Book.Iso
