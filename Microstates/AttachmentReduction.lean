import Microstates.ScalarAttachment
import Microstates.GroupAttachments
import Microstates.AbsoluteStage

/-! The connecting maps follow if a common factor admits the prescribed
generating families. The embeddings of the finite bases may vary. -/
namespace Microstates.AttachmentReduction
set_option Elab.async false
open CStarAbsorption Complementation StageIdentification CanonicalTrace PairAmalgam
  AttachmentModel GroupAttachments ShuffleDiagram StageAttachment StagePairs StageModel
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

variable {D P H G : Type} [CommGroup D] [Fintype D] [Group P] [Group H] [Group G]
    (m : Diagram D P (D × H) G) (L : Type) [Group L]

def HasStage : Prop := Realizes (state P) (state H) (projection m)
  (fun _ => (Fintype.card D : ℂ)⁻¹) (state L)

def HasReference (B : Type) [Group B] : Prop :=
  Realizes (state B) (state (FreeGroup ℕ)) (fun _ : Unit => (1 : Alg B))
    (fun _ => 1) (state L)

theorem stageIso (h : GroupAttachments.Stage m) (k : HasStage m L) : Nonempty (Iso G L) := by
  obtain ⟨e,he⟩ := AttachmentModel.compare (state P) (state H) (projection m)
    (fun _ => (Fintype.card D : ℂ)⁻¹) (state G) (state L) h k
  exact ⟨⟨e,he⟩⟩

theorem referenceIso (B : Type) [Group B] [Finite B] (h : HasReference L B) :
    Nonempty (Iso (T B) L) := by
  obtain ⟨e,he⟩ := AttachmentModel.compare (state B) (state (FreeGroup ℕ)) (fun _ : Unit => (1 : Alg B))
    (fun _ => 1) (state (T B)) (state L) (ScalarAttachment.reference B) h
  exact ⟨⟨e,he⟩⟩

def reverseIso {X Y : Type} [Group X] [Group Y] (e : Iso X Y) : Iso Y X where
  e := e.e.symm
  trace y := by
    rw [← e.trace (e.e.symm y),StarAlgEquiv.apply_symm_apply]

attribute [local instance] StageSplit.ab StageSplit.finiteBase

structure Families : Prop where
  scalar : ∀ n, HasReference L (A n)
  fresh : ∀ n, HasStage (freshDiagram n) L
  finalStage : ∀ n, HasStage (secondDiagram n) L

theorem models (h : Families L) : AbsoluteStage.Models := by
  intro n
  obtain ⟨a⟩ := referenceIso L (A n) (h.scalar n)
  obtain ⟨b⟩ := stageIso _ L (GroupAttachments.fresh n) (h.fresh n)
  obtain ⟨c⟩ := stageIso _ L (GroupAttachments.secondStage n) (h.finalStage n)
  exact ⟨⟨update (reverseIso b) (reverseIso a)⟩,⟨update (reverseIso c) (reverseIso a)⟩⟩

theorem connecting (h : Families Passage.FreeTwo) : ConnectingResult.Statement := by
  obtain ⟨init⟩ := stageIso _ _ (GroupAttachments.secondStage 0) (h.finalStage 0)
  exact AbsoluteStage.connecting (models _ h) init

end
end Microstates.AttachmentReduction
