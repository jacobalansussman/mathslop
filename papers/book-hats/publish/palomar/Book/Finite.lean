import Book.Numerical
namespace Book

/-- A decidable quantified range with a proof of its interpretation. -/
def every (a b : ℕ) (p : ℕ → Bool) :=
  (List.range' a (b+1-a)).all p

theorem every_get {a b x : ℕ} {p : ℕ → Bool}
    (h : every a b p = true) (hl : a ≤ x) (hr : x ≤ b) : p x = true :=
  List.all_eq_true.mp h x (List.mem_range'_1.mpr (by omega))

def windowRun (d hi U : ℕ) : Bool :=
  every (M (d+1)) (C (d+1) - 2*(d+1)) fun m =>
    every (U+1) hi fun t => decide (m ≤ proj d t + proj (d+1) (m-t))

def faceRun (d U Q : ℕ) : Bool :=
  every 0 U fun t => decide (t ≤ proj d t + Q)

def tailRun (d J Q : ℕ) : Bool :=
  every 0 J fun w =>
    let z := (d+1)^(d+1) - (d+1)^d + w
    decide (z + 2*Q ≤ proj (d+1) z)

def middleRun (d hi U J Q : ℕ) := windowRun d hi U && faceRun d U Q && tailRun d J Q

theorem middle_sound {d hi U J Q : ℕ} (hc : C (d+1) < (d+2)*(hi+1)+2*(d+1))
    (hw : middleRun d hi U J Q = true) :
    CheckMiddle d U J Q (proj d) (proj (d+1)) := by
  simp only [middleRun,Bool.and_eq_true] at hw
  obtain ⟨⟨h1,h2⟩,h3⟩ := hw
  refine ⟨?_,?_,?_⟩
  · intro m t hr ht
    obtain ⟨hlo,hhi⟩ := hr
    have hl := ht.2
    have htu : t ≤ hi := by
      by_contra! h
      have hh := Nat.mul_le_mul_left (d+2) (show hi+1 ≤ t from h)
      omega
    by_contra! hu
    unfold windowRun at h1
    have h := every_get h1 hlo (by omega)
    exact not_le.mpr ht.1.2.2 (of_decide_eq_true (every_get h hu htu))
  · intro t ht
    unfold faceRun at h2
    exact of_decide_eq_true (every_get h2 (Nat.zero_le t) ht)
  · intro w hw
    unfold tailRun at h3
    exact of_decide_eq_true (every_get h3 (Nat.zero_le w) hw)

def rigidRun (d : ℕ) :=
  every (M d+1) (M (d+1)/(d+2)) fun t =>
    decide (M (d+1) ≤ proj d t + proj (d+1) (M (d+1)-t))

theorem rigid_sound {d : ℕ} (h : rigidRun d = true)
    (t : ℕ) (ht : Light d (proj d) (proj (d+1)) (M (d+1)) t) : t = M d := by
  have hl := ht.1.1
  have hu : t ≤ M (d+1)/(d+2) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact ht.2)
  by_contra! hn
  unfold rigidRun at h
  exact not_le.mpr ht.1.2.2 (of_decide_eq_true (every_get h (show M d + 1 ≤ t by omega) hu))

/-- The finite part of the value and rigidity arguments as four booleans. -/
def allFinite :=
  fourRun && middleRun 4 571 321 495 16 && middleRun 5 7156 3450 6093 16 &&
    every 1 5 rigidRun

/-- The remaining uniform input. These fields have no requirement about
properness, page strategies, or a finite certificate. -/
structure UniformFacts : Prop where
  ordinary : ∀ d, 1 ≤ d → Ordinary d (proj d)
  frames : ∀ d, 6 ≤ d → ∀ m, InRange (d+1) m → Nonempty (Frame d (proj d) (proj (d+1)) m)

def UniformFacts.data (U : UniformFacts) (h : allFinite = true) : ProjectionData := by
  simp only [allFinite,Bool.and_eq_true] at h
  exact ⟨proj,fun d hd => U.ordinary d (by omega),four_of_check h.1.1.1,
    middle_sound (by decide) h.1.1.2,middle_sound (by decide) h.1.2,U.frames⟩

structure EqualityFacts : Prop where
  cube : ∀ k, 2 ≤ k → ∀ P : Family k, P.card = k^k → cost P = P.card → Full P
  strict : ∀ d, 6 ≤ d → ∀ t, Light d (proj d) (proj (d+1)) (M (d+1)) t → t = M d

def EqualityFacts.data (E : EqualityFacts) (U : UniformFacts)
    (h : allFinite = true) : RigidityInputs proj where
  ordinary := U.ordinary
  closedCube := E.cube
  strict := by
    intro d hd t ht
    by_cases h6 : 6 ≤ d
    · exact E.strict d h6 t ht
    simp only [allFinite,Bool.and_eq_true] at h
    exact rigid_sound (every_get h.2 hd (by omega)) t ht

theorem value_if (U : UniformFacts) (check : allFinite = true) (k : ℕ) (hk : 3 ≤ k) :
    Eventual k (C k) := eventual_of_inputs (U.data check).toInputs hk

end Book
