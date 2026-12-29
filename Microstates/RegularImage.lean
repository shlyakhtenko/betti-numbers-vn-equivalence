import Microstates.RegularSpan
import Microstates.CanonicalTrace

namespace Microstates.RegularImage
open CStarAbsorption GraphClosure BoundedClosure Complementation CanonicalTrace
open scoped Classical ComplexOrder
noncomputable section
variable {A G : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : FaithfulTracialState A) (v : G →* unitary A)
local notation "S" => StarAlgebra.adjoin ℂ (Set.range fun g => Subtype.val (v g))
local notation "N" => BoundedClosure.algebra τ S
local notation "μ" => closedStageState τ N

set_option maxHeartbeats 1500000 in
theorem extend (hc : WickLimit.Complete τ)
    (ht : ∀ g, τ.positiveMap (v g).val = if g = 1 then 1 else 0) :
    ∃ f : (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ] A,
      Function.Injective f ∧ (∀ a, τ.positiveMap (f a) = groupVectorFunctional a.val) ∧
      (∀ g, f (regular G g).val = (v g).val) ∧ f.range = N := by
  have onto := traceGNSInclusion_surjective_of_closed_balls μ (balls τ S hc)
  obtain ⟨e,tr,gen⟩ := RegularExtension.extend μ (RegularSpan.lift v τ) onto ht
    (RegularSpan.total v τ)
  let f := (BoundedClosure.algebra τ S).subtype.comp (RegularExtension.asHom e.symm)
  refine ⟨f,fun _ _ h => e.symm.injective (Subtype.ext h),?_,?_,?_⟩
  · intro a
    have h := tr (e.symm a)
    rw [StarAlgEquiv.apply_symm_apply] at h
    exact h.symm
  · intro g
    have h : e (RegularSpan.lift v τ g).val = (regular G g).val := Subtype.ext (gen g)
    exact congrArg Subtype.val (e.symm_apply_eq.mpr h.symm)
  · apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      exact (e.symm a).property
    · intro x hx
      exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩

end
end Microstates.RegularImage
