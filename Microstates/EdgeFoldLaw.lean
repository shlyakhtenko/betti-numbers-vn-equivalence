import Microstates.EdgeRecovery

namespace Microstates.EdgeFoldLaw
open CStarAbsorption EdgeFold EdgeInterval WickCalculus EdgeShift MeasureTheory
  EdgeBound WickChain
open scoped ComplexOrder CStarAlgebra ContinuousFunctionalCalculus
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (τ : FaithfulTracialState A) {p q x : A}

def sample : C(UnitAddCircle, ℂ) :=
  ⟨fun z => (circleSemicircle z : ℂ),
    Complex.continuous_ofReal.comp circleSemicircle_continuous⟩

theorem distribution (L : Law τ p q x) {v : A} (hv : v = p ∨ v = q)
    (f : Polynomial ℂ) :
    τ.positiveMap (v * Polynomial.aeval (calcHom L.adj (bound τ L) folded) f) =
      τ.positiveMap v * vacuumFunctional (Polynomial.aeval (semicircularOperator PUnit.{1}) f) := by
  let G := circle L.adj (bound τ L)
  have e : G.toAlgHom.comp (Polynomial.aeval sample) =
      Polynomial.aeval (calcHom L.adj (bound τ L) folded) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,Polynomial.aeval_X,Polynomial.aeval_X]
    rfl
  rw [← e,AlgHom.comp_apply,StarAlgHom.coe_toAlgHom]
  have r := EdgeCalculus.circleTrace τ L hv (Polynomial.aeval sample f)
  refine r.trans ?_
  rw [polynomial_vacuum_semicircleMeasure,← circleSemicircle_measurePreserving.map_eq,
    integral_map circleSemicircle_measurePreserving.measurable.aemeasurable
      (show Continuous (fun z : ℝ => f.eval (z : ℂ)) by fun_prop).aestronglyMeasurable]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  simpa only [Polynomial.aeval_def,Algebra.algebraMap_self,Polynomial.eval₂_id,
    ContinuousMap.evalAlgHom_apply,sample] using
    (Polynomial.aeval_algHom_apply (ContinuousMap.evalAlgHom ℂ ℂ z) sample f).symm

theorem centered (L : Law τ p q x) {v : A} (hv : v = p ∨ v = q) (k : ℕ) :
    τ.positiveMap (v * wick (calcHom L.adj (bound τ L) folded) (k+1)) = 0 := by
  rw [← WickMoments.eval, distribution τ L hv]
  exact mul_eq_zero_of_right _ (wickOperator_centered PUnit.{1} k)

omit [PartialOrder A] [StarOrderedRing A] [Nontrivial A] in
theorem adjoint (F : D →⋆ₐ[ℂ] A) : star (F folded) = F folded := by
  rw [← map_star]
  congr 1
  apply ContinuousMap.ext
  intro t
  change star (fold t.val : ℂ) = _
  simp [folded]

end
end Microstates.EdgeFoldLaw
