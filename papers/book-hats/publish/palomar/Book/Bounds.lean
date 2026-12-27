import Book.Envelope
import Book.Rigidity

/-! Small-dimensional envelope certificates and the assembly of the
uniform proof. None of the external mathematical inputs is declared as an axiom. -/
namespace Book
variable {d : ℕ} {f g : ℕ → ℕ}

structure Caps (d : ℕ) (f g : ℕ → ℕ) where
  U : ℕ
  J : ℕ
  Q : ℕ
  thin : ∀ m t, InRange (d+1) m → Light d f g m t → t ≤ U
  gap : U < M d + (d+1)^(d+1-2)
  fit : 2*U ≤ (d+1)^d + M d
  width : (d+1)^d + (d+1)^2 ≤ J + 2*(d+1) + (M d+1)/2
  lower : ∀ t ≤ U, t ≤ f t + Q
  tail : ∀ w ≤ J, ((d+1)^(d+1) - (d+1)^d + w) + 2*Q ≤
    g ((d+1)^(d+1) - (d+1)^d + w)

theorem budget_of_caps (B : Caps d f g) : Budget d f g := by
  have hM : M (d+1) = (d+1)^(d+1) + M d := rfl
  constructor
  · intro m t hm ht
    have := B.thin m t hm ht
    have := B.gap
    have := hm.1
    omega
  · intro m t v u hm ht hv hvu huv htu
    have ht' := B.thin m t hm ht
    have hv' := B.thin m v hm hv
    have hl := hm.1
    have hu := hm.2
    unfold C at hu
    have h0 := hv.1.1
    have h1 := ht.1.1
    have h2 := B.lower _ ht'
    have h3 := B.lower _ (huv.trans hv')
    have h4 := B.width
    have h5 := B.fit
    have h6 : (d+1)^d ≤ (d+1)^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
    let w := (m-t-u) - ((d+1)^(d+1) - (d+1)^d)
    have hw : w ≤ B.J := by unfold w; omega
    have he : (d+1)^(d+1) - (d+1)^d + w = m-t-u := by unfold w; omega
    have hh := B.tail _ hw
    rw [he] at hh
    omega

/-- Table entries for the two intermediate dimensions. Only unary
inequalities remain after these reductions. -/
def CheckMiddle (d U J Q : ℕ) (f g : ℕ → ℕ) : Prop :=
  (∀ m t, InRange (d+1) m → Light d f g m t → t ≤ U) ∧
  (∀ t ≤ U, t ≤ f t + Q) ∧
  (∀ w ≤ J, ((d+1)^(d+1) - (d+1)^d + w) + 2*Q ≤ g ((d+1)^(d+1) - (d+1)^d + w))

theorem five (h : CheckMiddle 4 321 495 16 f g) : Budget 4 f g :=
  budget_of_caps ⟨321,495,16,h.1,by decide,by decide,by decide,h.2.1,h.2.2⟩

theorem six (h : CheckMiddle 5 3450 6093 16 f g) : Budget 5 f g :=
  budget_of_caps ⟨3450,6093,16,h.1,by decide,by decide,by decide,h.2.1,h.2.2⟩

structure ProjectionData where
  F : ℕ → ℕ → ℕ
  ordinary : ∀ d, 3 ≤ d → Ordinary d (F d)
  four : FourTable (F 3) (F 4)
  fiveCheck : CheckMiddle 4 321 495 16 (F 4) (F 5)
  sixCheck : CheckMiddle 5 3450 6093 16 (F 5) (F 6)
  frames : ∀ d, 6 ≤ d → ∀ m, InRange (d+1) m → Nonempty (Frame d (F d) (F (d+1)) m)

def ProjectionData.toInputs (B : ProjectionData) : Inputs where
  F := B.F
  ordinary := B.ordinary
  four := B.four
  larger := by
    intro d hd
    by_cases h : d = 4
    · subst d; exact five B.fiveCheck
    by_cases h : d = 5
    · subst d; exact six B.sixCheck
    exact budget_of_frames (B.frames _ (by omega))

theorem stabilized (H : ProjectionData) (k : ℕ) (hk : 3 ≤ k) :
    Eventual k (1 + (∑ j ∈ Finset.range k, (j+1)^(j+1)) + k^2) := by
  rw [← M_sum]
  exact eventual_of_inputs H.toInputs hk

end Book
