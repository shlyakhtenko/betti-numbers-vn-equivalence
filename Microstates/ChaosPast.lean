import Microstates.ChaosDensity
import Microstates.TimePast
import Microstates.RotationCauchy
import CStarAbsorption.FaithfulMomentNorm

namespace Microstates.ChaosPast
open CStarAbsorption ChaosParseval TimePast
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {S : ℝ → I → A}
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "L" => τ.positiveMap.toLinearMap

theorem contractive (x : A) : ‖J x‖ ≤ ‖x‖ := by
  letI : Nontrivial A := ⟨1,0,fun he => by
    have h := τ.normalized
    rw [he,map_zero] at h
    exact zero_ne_one h⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← RotationCauchy.sq]
  have h := faithfulState_moment_upper_bound τ _ (star_mul_self_nonneg x) 1
  rw [pow_one, pow_one, CStarRing.norm_star_mul_self, ← sq] at h
  exact h

theorem inner_eq (x y : A) : inner ℂ (J x) (J y) = L (star x * y) := by
  rw [traceHilbertInclusion_inner]
  rfl

theorem closure_eq (D : StarSubalgebra ℂ A) :
    (D.toSubalgebra.toSubmodule.map J).topologicalClosure =
    ((BoundedClosure.algebra τ D).toSubalgebra.toSubmodule.map J).topologicalClosure := by
  refine le_antisymm (Submodule.topologicalClosure_mono (Submodule.map_mono ?_))
    (Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _))
  · exact fun _ h => BoundedClosure.inc τ D h
  rintro _ ⟨z,hz,rfl⟩
  exact (BoundedClosure.mem τ D).mp hz

theorem dense {V : ℝ → StarSubalgebra ℂ A} (hs : IncrementLaw.Law L V S)
    (sa : ∀ t ≥ 0, ∀ i, star (S t i) = S t i)
    (hb : ∀ a b, 0 ≤ a → a ≤ b → ∀ i, ‖S b i - S a i‖ ≤ 2 * Real.sqrt (b-a))
    (zero : ∀ i, S 0 i = 0) (t : ℝ) :
    ((allLayers S t).map J).topologicalClosure =
      ((W τ S t).toSubalgebra.toSubmodule.map J).topologicalClosure := by
  classical
  refine Eq.trans ?_ (closure_eq τ (raw S t))
  exact ChaosDensity.dense J (inner_eq τ) (contractive τ) (RotationCauchy.faithful τ)
    (IncrementLaw.increments (RotationCauchy.faithful τ) hs) sa hb
    (fun y => ⟨traceHilbertRight τ y,traceHilbertRight_inclusion τ y⟩)
    (fun y => ⟨traceHilbertLeft τ y,traceHilbertLeft_inclusion τ y⟩) zero t

end
end Microstates.ChaosPast
