import Microstates.AttachmentModel
import Microstates.StageSeparation
import CStarAbsorption.NormalGNSOnto

/-! Tracial presentation of the stage attachments in Section 5. -/
namespace Microstates.GroupAttachments
set_option Elab.async false
open CStarAbsorption Complementation StageIdentification CanonicalTrace PairAmalgam
  CharacterCorner CharacterBlocks CornerFamily AttachmentModel StageSeparation
open scoped ComplexOrder Classical
noncomputable section
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

variable {D P H G : Type} [CommGroup D] [Fintype D] [Group P] [Group H] [Group G]
    (m : Diagram D P (D × H) G)

def projection (χ : AddChar (Additive D) ℂ) : Alg P :=
  block (D := Additive D) ((regular P).comp m.a) χ

def Stage : Prop := Realizes (state P) (state H) (projection m)
  (fun _ => (Fintype.card D : ℂ)⁻¹) (state G)

theorem stage (h : Separated m) : Stage m := by
  obtain ⟨l,r,_,_,tl,gl,_,eq,ht,gen,_,hf⟩ := h
  have onto := traceGNSInclusion_surjective_of_normal (groupVonNeumannAlgebra G)
    (state G) (CanonicalTrace.normal G)
  refine ⟨l,put r,⟨onto,CharacterCorner.mul r,adjoint r,?_,gen,hf⟩,tl,?_,ht⟩
  · intro i
    have a : (state G).positiveMap (put r i 1) =
        (Fintype.card D : ℂ)⁻¹ * (state H).positiveMap 1 := ht i 1
    rw [a,(state H).normalized,mul_one]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · intro i
    rw [eq]
    exact transfer (units m) ((regular P).comp m.a) l.toLinearMap
      (fun d => gl (m.a d.toAdd.toMul)) i

open StageSplit StageAttachment
attribute [local instance] StageSplit.ab StageSplit.finiteBase

theorem fresh (n : ℕ) : Stage (freshDiagram n) := stage _ (StageSeparation.fresh n)
theorem initial (n : ℕ) : Stage (firstDiagram n) := stage _ (StageSeparation.initial n)
theorem secondStage (n : ℕ) : Stage (secondDiagram n) := stage _ (StageSeparation.secondStage n)

end
end Microstates.GroupAttachments
