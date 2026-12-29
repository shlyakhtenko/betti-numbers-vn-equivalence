import Microstates.ChaosPast
import Microstates.ChaosDefect

namespace Microstates.ChaosExpectation
open CStarAbsorption ChaosParseval TimePast TraceDistance ChaosPast
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {S : ℝ → I → A}
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "L" => τ.positiveMap.toLinearMap

theorem expectation {D : StarSubalgebra ℂ A} {E : A → A} (he : IsExpectation L D E)
    (x : A) :
    proj J D.toSubalgebra.toSubmodule (J x) = J (E x) := by
  apply characterize J _ _ _ (Submodule.le_topologicalClosure _ ⟨_,he.mem x,rfl⟩)
  intro z hz
  rw [← map_sub, inner_eq τ]
  exact orthogonal_left he x hz

theorem distance {D : StarSubalgebra ℂ A} {E : A → A} (he : IsExpectation L D E)
    {P : Submodule ℂ A}
    (hd : (P.map J).topologicalClosure = (D.toSubalgebra.toSubmodule.map J).topologicalClosure)
    (x : A) :
    ‖J x - proj J P (J x)‖^2 = distanceSq L D x := by
  have eq (K M : Submodule ℂ (TraceHilbert (faithfulTraceOfState τ)))
      [K.HasOrthogonalProjection] [M.HasOrthogonalProjection] (h : K = M) :
      K.starProjection = M.starProjection := by subst M; rfl
  have h : proj J P = proj J D.toSubalgebra.toSubmodule := eq _ _ hd
  rw [h, expectation τ he, ← map_sub, ← RotationCauchy.sq,
    distanceSq_eq he (RotationCauchy.faithful τ).nonneg]

theorem of_exists {D : StarSubalgebra ℂ A}
    (he : ∃ E : A →ₗ[ℂ] A, IsExpectation L D E) {P : Submodule ℂ A}
    (hd : (P.map J).topologicalClosure = (D.toSubalgebra.toSubmodule.map J).topologicalClosure)
    (x : A) : ‖J x - proj J P (J x)‖^2 = distanceSq L D x := by
  obtain ⟨E,hE⟩ := he
  exact distance τ hE hd x

end
end Microstates.ChaosExpectation
