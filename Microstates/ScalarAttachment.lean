import Microstates.AttachmentModel
import Microstates.ScalarSeparation
import CStarAbsorption.NormalGNSOnto

/-! Tracial presentation of the scalar reference product in Section 5. -/
namespace Microstates.ScalarAttachment
set_option Elab.async false
open CStarAbsorption Complementation StageIdentification CanonicalTrace PairAmalgam
  AttachmentModel ShuffleDiagram
open scoped ComplexOrder Classical
noncomputable section
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

def Reference (B : Type) [Group B] : Prop :=
  Realizes (state B) (state (FreeGroup ℕ)) (fun _ : Unit => (1 : Alg B))
    (fun _ => 1) (state (T B))

theorem reference (B : Type) [Group B] [Finite B] : Reference B := by
  obtain ⟨l,r,_,_,tl,tr,gen,hf⟩ := ScalarSeparation.reference B
  have onto := traceGNSInclusion_surjective_of_normal (groupVonNeumannAlgebra (T B))
    (state (T B)) (CanonicalTrace.normal (T B))
  refine ⟨l,(fun _ : Unit => r.toLinearMap),⟨onto,fun _ => map_mul r,fun _ => map_star r,
    ?_,?_,fun i => by cases i; exact hf⟩,tl,?_,?_⟩
  · intro i
    change (state (T B)).positiveMap (r 1) ≠ 0
    rw [map_one,(state (T B)).normalized]; exact one_ne_zero
  · intro S hl hr; exact gen S hl (hr ())
  · intro i; change l 1 = r 1; rw [map_one,map_one]
  · intro i x; rw [one_mul]; exact tr x

end
end Microstates.ScalarAttachment
