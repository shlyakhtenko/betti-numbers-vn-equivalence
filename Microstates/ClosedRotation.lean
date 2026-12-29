import Microstates.ClosureEquiv
import Microstates.RawRotation

namespace Microstates.ClosedRotation
open CStarAbsorption JointRotation TimePast
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {B : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
    {u : ℝ → I → unitary A} {R : ℝ → I → A}

theorem equiv (hc : WickLimit.Complete τ)
    (hs : IncrementLaw.Law τ.positiveMap.toLinearMap B S)
    (hu : ∀ t ≥ 0, ∀ i, (u t i : A) ∈ B t)
    (hr : ∀ t ≥ 0, ∀ i, Related τ B S u (S t i) (R t i)) (t : ℝ) :
    ∃ θ : W τ S t ≃⋆ₐ[ℂ] W τ R t,
      (∀ a : W τ S t, τ.positiveMap (θ a).val = τ.positiveMap a.val) ∧
      ∀ s (h : 0 ≤ s) (k : s ≤ t) i,
        (θ ⟨S s i,TimePast.mem τ S h k i⟩).val = R s i := by
  obtain ⟨e,he⟩ := RawRotation.trace_equiv hs hu hr t
  obtain ⟨θ,tr,agree⟩ := ClosureEquiv.extend τ _ _ hc e (fun x => (he x).2)
  refine ⟨θ,tr,?_⟩
  intro s h k i
  let x : raw S t := ⟨S s i,StarAlgebra.subset_adjoin ℂ
    {z | ∃ a, 0 ≤ a ∧ a ≤ t ∧ ∃ j, S a j = z} ⟨s,h,k,i,rfl⟩⟩
  exact (congrArg Subtype.val (agree x)).trans
    ((RotationGraph.equality hs hu (he x).1 (hr s h i)).mpr rfl)

end
end Microstates.ClosedRotation
