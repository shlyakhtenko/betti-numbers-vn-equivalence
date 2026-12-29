import Microstates.FiniteApproximation
import Microstates.BundledReduction
import Microstates.FiniteBase

namespace Microstates.ScalarReference
open CStarAbsorption Complementation CanonicalTrace StageIdentification FreeBasis
  CornerGroupClosure BundledCorner CyclicFamily
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

theorem finite (D : Type) [Group D] [Finite D] : FiniteDimensional ℂ (Alg D) := by
  let V := Set.range (fun g => (regular D g).val)
  have h := FiniteBase.generated (state D) (regular D) ⊤ (RegularBase.total D) (by simp)
  have e : Submodule.span ℂ V = ⊤ := by
    rw [← RingDensity.span (regular D)]
    apply top_unique
    intro x _
    have hx : x ∈ Algebra.adjoin ℂ V := h ▸ (show x ∈ (⊤ : StarSubalgebra ℂ (Alg D)).toSubalgebra from trivial)
    exact (show Algebra.adjoin ℂ V ≤ (RingDensity.ring (regular D)).toSubalgebra from
      Algebra.adjoin_le (StarAlgebra.subset_adjoin ℂ V)) hx
  exact ⟨Submodule.fg_def.mpr ⟨V,Set.finite_range _,e⟩⟩

set_option maxHeartbeats 1800000 in
theorem scalar (D : Type) [Group D] [Finite D] :
    Bundled (state D) 1 1 (state F) (FreeGroup (Unit × ℕ)) := by
  letI := finite D
  obtain ⟨l,r,hl,hr⟩ := FiniteApproximation.model (state D)
  let e := FreeGroup.freeGroupCongr (Equiv.punitProd ℕ : Unit × ℕ ≃ ℕ)
  have hp := FreeBasis.reindex (state F) l r hr e
  let v := r.comp e.toMonoidHom
  refine ⟨l,?_⟩
  rw [map_one]
  refine ⟨FreeBasis.rep v,hl,?_,?_,?_⟩
  · intro g
    split
    · subst g
      rw [(FreeBasis.rep v).one,(state F).normalized]
    · exact hp.trace _ ‹_›
  · have h : {x | ∃ a ∈ l.range, (1 : Alg F)*a*1 = x} = Set.range l := by
      ext x
      simp only [one_mul,mul_one,Set.mem_setOf_eq,exists_eq_right]
      rfl
    exact (congrArg (fun S => CornerWord.Free (state F) (pair (state F) (FreeBasis.rep v) S)) h).mpr
      (FreeBasis.closed (state F) l v hp)
  · intro S hs hu
    apply hp.generate S hs
    intro g
    apply hu
    intro ε he
    exact ⟨_,Submodule.subset_span ⟨g,rfl⟩,by
      change ThreeSteps.gap (state F) (v g).val (v g).val < ε
      simpa [ThreeSteps.gap] using he⟩

open BundledReduction StageAttachment AttachmentReduction

theorem reference (D : Type) [Group D] [Finite D] :
    Nonempty (Iso (ShuffleDiagram.T D) F) :=
  identify F one_ne_zero (BundleApplications.reference D) (scalar D)

attribute [local instance] StageSplit.ab StageSplit.finiteBase
set_option maxHeartbeats 1800000 in
theorem connecting (rank : Iso F Passage.FreeTwo)
    (fresh : ∀ n, HasStage (freshDiagram n) F)
    (finalStage : ∀ n, Final F n) : ConnectingResult.Statement := by
  have h : Models F := ⟨fun n => scalar (StagePairs.A n),fresh,finalStage⟩
  obtain ⟨e⟩ := stage F 0 (finalStage 0)
  exact AbsoluteStage.connecting (models F h) (update rank (reverseIso e))

end
end Microstates.ScalarReference
