import Guard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.EulerCell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Length

/-! Quotient presentations follow from nonpositive cohomology at the corners.
    The bottom row need not be exact in negative degrees.
    The composition step adapts the proof of QSlot.IsQuotient.comp to a
    single top (OpenAI, BSD/SharedCat/QSlotDefs.lean, Apache 2.0). -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD.SharedCat BSD.P2 CategoryTheory CategoryTheory.Limits
namespace SACPlus
attribute [local instance] Abelian.hasFiniteBiproducts

variable {Y C : Type*} [AddCommGroup Y] [Preorder Y] [IsOrderedAddMonoid Y]
  [Category* C] [Abelian C]
variable {R : ChDiagram Y C} {D : Y} {ps : List (Cut Y)} {g : Cut Y}

def Upper (R : ChDiagram Y C) (ps : List (Cut Y)) (D : Y) : Prop :=
  ∀ qs : List (Cut Y), qs.Sublist ps → (R.obj (D - (qs.sum : Y))).IsLE 0

lemma Upper.drop (h : Upper R (g :: ps) D) : Upper R ps D :=
  fun qs hq => h qs (hq.cons g)

lemma Upper.below (h : Upper R (g :: ps) D) : Upper R ps (D - g.val) := by
  intro qs hq
  have ht := h (g::qs) (hq.cons_cons g)
  simpa only [List.sum_cons, Nonneg.coe_add, sub_add_eq_sub_sub] using ht

lemma Upper.slot (h : Upper R ps D) : ((KSlot R ps).obj D).IsLE 0 :=
  Slot.isLE ps R D 0 h

theorem quotientAtTop (R : ChDiagram Y C) (ps : List (Cut Y)) :
    ∃ π : cohom R 0 ⟶ cohom (KSlot R ps) 0, ∀ D, Upper R ps D →
      QSlot.IsProjection (cohom R 0) ps (π.app D) := by
  induction ps with
  | nil =>
    let e : cohom R 0 ≅ cohom (KSlot R []) 0 :=
      Functor.isoWhiskerRight (Slot.nil.app R).symm _
    refine ⟨e.hom, fun D _ => ⟨?_, inferInstance, ?_⟩⟩
    · simp [QSlot.Kills]
    · intro B u _
      exact ⟨e.inv.app D ≫ u, by simp⟩
  | cons g ps ih =>
    obtain ⟨π,hπ⟩ := ih
    let ρ : cohom (KSlot R ps) 0 ⟶ cohom (KSlot R (g::ps)) 0 :=
      Functor.whiskerRight (Slot.addCut g ps R) _
    refine ⟨π ≫ ρ, fun D h => ?_⟩
    have proj := hπ D h.drop
    have low := hπ (D-g.val) h.below
    have hz := h.below.slot
    have ep : Epi (ρ.app D) :=
      (Slot.consLES g ps R D).epi_g 0 (CochainComplex.isZero_of_isLE _ 0 _)
    have ex : ExactPair (QSlot.inc (cohom (KSlot R ps) 0) g D) (ρ.app D) :=
      (Slot.consLES g ps R D).exact₂ 0
    simp only [NatTrans.comp_app]
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|mem
      · rw [π.naturality_assoc, ex.zero, comp_zero]
      · rw [← Category.assoc, proj.kills p mem, zero_comp]
    · have := proj.epi
      infer_instance
    · intro B u hu
      obtain ⟨v,hv⟩ := proj.factors u (fun p hp => hu p (List.mem_cons_of_mem _ hp))
      have hzero : QSlot.inc (cohom (KSlot R ps) 0) g D ≫ v = 0 := by
        have := low.epi
        rw [← cancel_epi (π.app (D-g.val)),comp_zero,← π.naturality_assoc,hv]
        exact hu g List.mem_cons_self
      exact ⟨ex.desc v hzero, by rw [Category.assoc,ex.g_desc,hv]⟩

theorem Upper.presents (h : Upper R ps D) : Nonempty (Presents R D ps) := by
  obtain ⟨π,hπ⟩ := quotientAtTop R ps
  exact ⟨⟨π,hπ _ h⟩⟩

theorem lengthEpi {L : LocalLen C} (w : L.WorksOn R) {qs : List (Cut Y)}
    (f : (cohom (KSlot R ps) 0).obj D ⟶ (cohom (KSlot R qs) 0).obj D)
    (hf : Epi f) :
    (L.slotStat R).betti qs D 0 ≤ (L.slotStat R).betti ps D 0 :=
  L.len_epi f (w ps D 0) (w qs D 0)

end SACPlus
