import Microstates.GeneratorDensity
import Microstates.FreePartner
import Microstates.AttachmentReduction

namespace Microstates.ScalarGeneration
set_option Elab.async false
open CStarAbsorption Complementation StageIdentification CanonicalTrace
  AttachmentReduction FreePartner FreePair ShuffleDiagram
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {B I : Type} [Group B]
set_option maxHeartbeats 2000000

def Generates (l : Alg B →⋆ₐ[ℂ] Alg (FreeGroup I)) (r : Alg F →⋆ₐ[ℂ] Alg (FreeGroup I)) :=
  ∀ i, (regular (FreeGroup I) (FreeGroup.of i)).val ∈ MomentClosure.close
    (state (FreeGroup I)) (StarAlgebra.adjoin ℂ (Set.range l ∪ Set.range r))

theorem reference (l : Alg B →⋆ₐ[ℂ] Alg (FreeGroup I)) (r : Alg F →⋆ₐ[ℂ] Alg (FreeGroup I))
    (hl : ∀ a, (state (FreeGroup I)).positiveMap (l a) = (state B).positiveMap a)
    (hr : ∀ a, (state (FreeGroup I)).positiveMap (r a) = (state F).positiveMap a)
    (hf : Independent (state (FreeGroup I)) l r) (hg : Generates l r) :
    HasReference (FreeGroup I) B := by
  have onto := traceGNSInclusion_surjective_of_normal (groupVonNeumannAlgebra (FreeGroup I))
    (state (FreeGroup I)) (CanonicalTrace.normal (FreeGroup I))
  refine ⟨l,(fun _ : Unit => r.toLinearMap),⟨onto,fun _ => map_mul r,fun _ => map_star r,
    ?_,?_,fun i => by cases i; exact ScalarSeparation.singleton _ l.range r hf⟩,hl,?_,?_⟩
  · intro i
    change (state (FreeGroup I)).positiveMap (r 1) ≠ 0
    rw [map_one,(state (FreeGroup I)).normalized]; exact one_ne_zero
  · intro S h k a ε he
    have le : StarAlgebra.adjoin ℂ (Set.range l ∪ Set.range r) ≤ S :=
      StarAlgebra.adjoin_le (Set.union_subset h (k ()))
    obtain ⟨y,hy,gy⟩ := GeneratorDensity.test _ hg a ε he
    exact ⟨y,le hy,gy⟩
  · intro i; change l 1 = r 1; rw [map_one,map_one]
  · intro i x; rw [one_mul]; exact hr x

theorem identify [Finite B] (l : Alg B →⋆ₐ[ℂ] Alg (FreeGroup I))
    (r : Alg F →⋆ₐ[ℂ] Alg (FreeGroup I))
    (hl : ∀ a, (state (FreeGroup I)).positiveMap (l a) = (state B).positiveMap a)
    (hr : ∀ a, (state (FreeGroup I)).positiveMap (r a) = (state F).positiveMap a)
    (hf : Independent (state (FreeGroup I)) l r) (hg : Generates l r) :
    Nonempty (Iso (T B) (FreeGroup I)) :=
  referenceIso _ _ (reference l r hl hr hf hg)

end
end Microstates.ScalarGeneration
