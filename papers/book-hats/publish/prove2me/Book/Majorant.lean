import Book.Polygon
namespace Book.Iso
noncomputable section
variable {d j t u b : ℕ}

theorem piece (d : ℕ) (_hb : 0 < b) (hl : b^(d+1) ≤ t) (hr : t ≤ (b+1)^(d+1)) :
    ∃ j ≤ d, V (d+1) b j ≤ t ∧ t ≤ V (d+1) b (j+1) := by
  let j := Nat.findGreatest (fun i => V (d+1) b i ≤ t) d
  have hj : j ≤ d := Nat.findGreatest_le d
  have h1 : V (d+1) b j ≤ t := Nat.findGreatest_spec (P:=fun i => V (d+1) b i ≤ t)
    (Nat.zero_le d) (by simpa using hl)
  refine ⟨j,hj,h1,?_⟩
  rcases hj.eq_or_lt with h|h
  · rw [h,Vlast];exact hr
  by_contra! he
  have h2 : j+1 ≤ j := Nat.le_findGreatest h he.le
  omega

theorem base_id (hd : 0 < d) (hj : j ≤ d) :
    d*(d+1)*V d d j = d*(d+1)*proj d (V d d j)+j*V d d j := by
  rw [box_eq hd hj];exact (area_id hd hj).symm

theorem face_id (hj : j ≤ d) (hu : u ≤ V d (d+1) j) :
    (d+1)*(d+1+1)*u ≤ (d+1)*(d+1+1)*proj d u + (d+1+1+j)*u := by
  have h := area_id (b:=d+1) (by omega) hj
  rw [← box_eq (by omega) hj] at h
  have hr := ratio (d:=d) (b:=V d (d+1) j) ⟨d+1,j,by omega,hj,rfl⟩ hu
  refine Nat.le_of_mul_le_mul_left ?_ (Vpos d (Nat.succ_pos d) j)
  linarith only [congrArg (fun z => z*u) h, Nat.mul_le_mul_left ((d+1)*(d+1+1)) hr]

theorem face_nat (hj : j ≤ d) (hl : V (d+1) (d+1) j ≤ t) (hr : t ≤ V (d+1) (d+1) (j+1)) :
    (d+1)*(d+1+1)*t+(d+1+1)*V (d+1) (d+1) j ≤
    (d+1)*(d+1+1)*proj (d+1) t+(d+1+1+j)*t := by
  have hb := base_id (Nat.succ_pos d) (show j ≤ d+1 by omega)
  let B := V (d+1) (d+1) j
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hl
  have hd : u ≤ V d (d+1) j := by
    rw [hu,Vlo hj,Vhi,Nat.succ_mul (d+1)] at hr;omega
  have ha := eq_at (b:=d+1) (by omega) hj (t:=t) (by rwa [← Vlo hj]) (by rwa [← Vhi])
  rw [← Vlo hj,hu,Nat.add_sub_cancel_left] at ha
  rw [hu,ha]
  linarith only [hb,face_id hj hd]

theorem face_bound (hd : 1 ≤ d) (ht : t ≤ (d+1)^d) :
    (d:ℝ)*((d:ℝ)+1)*((t:ℝ)-proj d t) ≤ poly d t := by
  by_cases ha : t ≤ d^d
  · have h := minimum _ _ (ha.trans_lt (M_gt _ hd))
    have h' : (t:ℝ) ≤ proj d t := by exact_mod_cast h
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h')).trans (poly_nonneg _ _)
  obtain _|d := d
  · omega
  obtain ⟨j,hj,hl,hr⟩ := piece d (by omega : 0 < d+1) (le_of_not_ge ha) ht
  apply le_trans _ (le_poly (show j ≤ d+1 by omega) t)
  have h := face_nat hj hl hr
  unfold L
  have hh := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at hh ⊢
  linarith only [hh]

theorem tail_bound (hd : 1 ≤ d) {n : ℕ} {z : ℝ} (hl : 0 ≤ z) (hr : z ≤ (((d+1)^d:ℕ):ℝ))
    (hn : (n:ℝ) = (((d+1)^(d+1):ℕ):ℝ) - (((d+1)^d:ℕ):ℝ) + z) :
    (d:ℝ)*((d:ℝ)+1)*((n:ℝ)-proj (d+1) n) ≤ poly d z - (d:ℝ)*(((d+1)^d:ℕ):ℝ) := by
  let K := (d+1)^(d+1)
  let v := (d+1)^d
  have h0 : v ≤ K := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : n ≤ K := by exact_mod_cast (by linarith : (n:ℝ) ≤ (((d+1)^(d+1):ℕ):ℝ))
  have h2 : K ≤ n+v := by
    exact_mod_cast (by linarith : (((d+1)^(d+1):ℕ):ℝ) ≤ (n:ℝ) + (((d+1)^d:ℕ):ℝ))
  have hg : K-n ≤ v := by omega
  have h := back d (k:=d+1) (by omega) hg
  change proj (d+1) (K-(K-n)) + proj d v = proj (d+1) K + proj d (v-(K-n)) at h
  rw [Nat.sub_sub_self h1] at h
  let u := v-(K-n)
  have hu : u ≤ v := Nat.sub_le _ _
  have he : u+K = n+v := by unfold u;omega
  have hz : z=(u:ℝ) := by
    change (n:ℝ) = (K:ℝ) - (v:ℝ) + z at hn
    have h' : (u:ℝ) + (K:ℝ) = (n:ℝ)+(v:ℝ) := by exact_mod_cast he
    linarith
  have eq : proj (d+1) K = K := cube_proj _ (by omega)
  have h3 : (n:ℝ) - proj (d+1) n = (u:ℝ) - proj d u - ((v:ℝ)-proj d v) := by
    have h' : (proj (d+1) n:ℝ) + proj d v = (K:ℝ) + proj d u := by rw [eq] at h; exact_mod_cast h
    have he' : (u:ℝ)+(K:ℝ) = (n:ℝ)+(v:ℝ) := by exact_mod_cast he
    linarith
  have h4 : ((d:ℝ)+1)*(proj d v:ℝ) = (d:ℝ)*(v:ℝ) := by
    exact_mod_cast sphere d (by omega : 0 < d+1)
  rw [h3,hz]
  change _ ≤ poly d u - (d:ℝ)*(v:ℝ)
  linarith only [face_bound hd hu,congrArg (fun w => (d:ℝ)*w) h4]
end
end Book.Iso
