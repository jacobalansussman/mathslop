import Book.Threshold

/-! Integer comparisons for the interpolation window. Only polynomial
inequalities are used to compare consecutive exponential ratios. -/
namespace Book.Iso
variable {n d c a b : ℕ}

theorem diff_lo (x h : ℕ) (n : ℕ) :
    x^(n+1)+(n+1)*h*x^n ≤ (x+h)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := Nat.mul_le_mul_right (x+h) ih
    rw [← pow_succ] at h1
    apply le_trans _ h1
    rw [pow_succ x (n+1),pow_succ x n]
    nlinarith [Nat.zero_le ((n+1)*h*x^n*h)]

theorem diff_hi (x h : ℕ) (n : ℕ) :
    (x+h)^(n+1) ≤ x^(n+1)+(n+1)*h*(x+h)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x+h) (n+1),pow_succ x (n+1)]
    have h1 := Nat.mul_le_mul_right x ih
    rw [pow_succ (x+h) n]
    rw [pow_succ (x+h) n] at h1
    nlinarith [Nat.zero_le ((n+1)*h*(x+h)^n*h)]

theorem up_ratio (n c : ℕ) (hn : 0 < n) :
    (n+c)^n * (n+1)^(n+1) ≤ n^n * (n+1+c)^(n+1) := by
  have h : ((n+c)*(n+1))^n * (n+1) ≤ (n*(n+1+c))^n * (n+1+c) := by
    obtain _|n := n
    · omega
    let x := (n+1)*(n+1+1+c)
    have e : (n+1+c)*(n+1+1) = x+c := by unfold x;ring
    rw [e]
    have hd := Nat.mul_le_mul_right (n+1+1+c) (diff_hi x c n)
    change (x+c)^(n+1)*(n+1+1) ≤ x^(n+1)*(n+1+1+c)
    have hh : (n+1)*c*(x+c)^n*(n+1+1+c) ≤ (x+c)^(n+1)*c := by
      rw [pow_succ]
      calc
        _ = (x+c)^n*x*c := by unfold x;ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    linarith only [hd,hh]
  rw [mul_pow,mul_pow] at h
  rw [pow_succ (n+1) n,pow_succ (n+1+c) n,← mul_assoc,← mul_assoc]
  exact h

theorem down_ratio (n : ℕ) :
    (n+2)^(n+2)*n^(n+1) ≤ (n+1)^(n+1)*(n+1)^(n+2) := by
  let x := (n+2)*n
  have h1 := Nat.mul_le_mul_right (n+1) (diff_lo x 1 n)
  have h2 : x^(n+1) ≤ (n+1)*1*x^n*(n+1) := by
    rw [pow_succ]
    calc
      _ ≤ x^n*((n+1)*(n+1)) := Nat.mul_le_mul_left _ (by unfold x;nlinarith)
      _ = _ := by ring
  have h3 : x^(n+1)*(n+2) ≤ (x+1)^(n+1)*(n+1) := by linarith only [h1,h2]
  rw [show x+1=(n+1)*(n+1) by unfold x;ring,show x=(n+2)*n by rfl,mul_pow,mul_pow] at h3
  rw [pow_succ (n+2) (n+1),pow_succ (n+1) (n+1)]
  linear_combination h3

theorem extend_ratio (hn : 0 < n) (he : a*n^n ≤ b*(n+c)^n) (hd : n ≤ d) :
    a*d^d ≤ b*(d+c)^d := by
  induction d, hd using Nat.le_induction with
  | base => exact he
  | succ d h ih =>
    have hd : 0 < d := by omega
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < d^d)
    have h1 := Nat.mul_le_mul_right ((d+1)^(d+1)) ih
    have h2 := Nat.mul_le_mul_left b (up_ratio d c (by omega))
    linarith only [h1,h2]

theorem lower_scale (d : ℕ) (hd : 6 ≤ d) : 4*(d+1)^d < 11*d^d := by
  by_cases h : d < 50
  · interval_cases d <;> decide
  have h0 : 4*(d+1)^(d+1) < 11*d^(d+1) := by
    clear hd
    have hh : 50 ≤ d := by omega
    clear h
    induction d, hh using Nat.le_induction with
    | base => decide
    | succ d h ih =>
      change 4*(d+2)^(d+2) < 11*(d+1)^(d+2)
      apply Nat.lt_of_mul_lt_mul_right (a:=d^(d+1))
      have h1 := Nat.mul_le_mul_left 4 (down_ratio d)
      have h2 := Nat.mul_lt_mul_of_pos_right ih (by positivity : 0 < (d+1)^(d+2))
      linarith only [h1,h2]
  rw [pow_succ (d+1) d,pow_succ d d] at h0
  by_contra! he
  have h1 := Nat.mul_le_mul_right d he
  linarith only [h0,h1,Nat.zero_le ((d+1)^d)]

theorem M_small (n : ℕ) (hn : 5 ≤ n) : 10*M n ≤ 11*n^n := by
  by_cases h : n < 10
  · interval_cases n <;> decide
  obtain _|n := n
  · omega
  have h' := Nat.mul_le_mul_right ((n+1)^n) (show 10 ≤ n+1 by omega)
  rw [M,pow_succ']
  linarith only [h',room n]

theorem shift_scale (d : ℕ) (hd : 6 ≤ d) :
    24*(M (d-1)+(d+1)^2) ≤ 5*(d+1)^(d-1) := by
  obtain _|n := d
  · omega
  have hn : 5 ≤ n := by omega
  have h1 := M_small _ hn
  have h2 := extend_ratio (n:=5) (c:=2) (a:=16807) (b:=3125) (by decide) (by decide) hn
  have h3 : 343*(n+2)^2 ≤ (n+2)^n := by
    have hl : 7^3 ≤ (n+2)^(n-2) := (Nat.pow_le_pow_left (by omega : 7 ≤ n+2) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have ht := Nat.mul_le_mul_right ((n+2)^2) hl
    rw [← pow_add,Nat.sub_add_cancel (by omega)] at ht
    exact ht
  change 24*(M n+(n+2)^2) ≤ 5*(n+2)^n
  linarith only [h1,h2,h3,Nat.zero_le ((n+2)^n)]

theorem upper_scale (d : ℕ) (hd : 6 ≤ d) : 117649*d^d ≤ 46656*(d+1)^d :=
  extend_ratio (n:=6) (c:=1) (by decide) (by decide) hd
end Book.Iso
