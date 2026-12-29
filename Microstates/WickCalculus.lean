import Microstates.WickNorm
import Microstates.SemicirclePhase

namespace Microstates.WickCalculus
open CStarAbsorption WickChain MeasureTheory
open scoped ComplexOrder ContinuousFunctionalCalculus
noncomputable section
variable {A : Type} [CStarAlgebra A] [Nontrivial A] {x : A}

theorem re_mem (h : ‖x‖ ≤ 2) (z : spectrum ℂ x) : z.val.re ∈ SemicircleInterval := by
  exact abs_le.mp ((Complex.abs_re_le_norm z.val).trans ((spectrum.norm_le_norm_of_mem z.property).trans h))

def restrict (h : ‖x‖ ≤ 2) : C(spectrum ℂ x, SemicircleInterval) :=
  ⟨fun z => ⟨z.val.re, re_mem h z⟩, (Complex.continuous_re.comp continuous_subtype_val).subtype_mk _⟩

def calcHom (sa : IsSelfAdjoint x) (h : ‖x‖ ≤ 2) : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] A :=
  (cfcHom sa.isStarNormal).comp ((restrict h).compStarAlgHom' ℂ ℂ)

theorem coordinate (sa : IsSelfAdjoint x) (h : ‖x‖ ≤ 2) :
    calcHom sa h semicircleComplexCoordinate = x := by
  have eq : (restrict h).compStarAlgHom' ℂ ℂ semicircleComplexCoordinate =
      (ContinuousMap.id ℂ).restrict (spectrum ℂ x) := by
    ext z
    exact sa.spectrumRestricts.rightInvOn z.property
  rw [calcHom, StarAlgHom.comp_apply, eq, cfcHom_id]

theorem polynomial (sa : IsSelfAdjoint x) (h : ‖x‖ ≤ 2) (p : Polynomial ℂ) :
    calcHom sa h (intervalComplexPolynomial p) = Polynomial.aeval x p := by
  have e : (calcHom sa h).toAlgHom.comp intervalComplexPolynomial = Polynomial.aeval x := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, StarAlgHom.coe_toAlgHom, intervalComplexPolynomial,
      Polynomial.aeval_X, coordinate]
  exact DFunLike.congr_fun e p

variable [PartialOrder A] [StarOrderedRing A] (τ : FaithfulTracialState A)

theorem vacuum (sa : IsSelfAdjoint x) (h : ‖x‖ ≤ 2) (hw : Standard τ.positiveMap.toLinearMap x)
    (f : C(SemicircleInterval, ℂ)) :
    τ.positiveMap (calcHom sa h f) =
      vacuumFunctional (semicircularComplexCalculus PUnit.{1} f) := by
  refine (intervalComplexPolynomial_dense PUnit.{1}).induction_on f ?_ ?_
  · exact isClosed_eq ((map_continuous τ.positiveMap).comp (map_continuous (calcHom sa h)))
      ((vacuumFunctionalCLM PUnit.{1}).continuous.comp
        (semicircularComplexCalculus_isometry PUnit.{1}).continuous)
  · intro p
    rw [polynomial, semicircularComplexCalculus_polynomial]
    exact WickMoments.polynomial τ.normalized hw p

def circle (sa : IsSelfAdjoint x) (h : ‖x‖ ≤ 2) : C(UnitAddCircle, ℂ) →⋆ₐ[ℂ] A :=
  let f : C(SemicircleInterval, UnitAddCircle) :=
    ⟨fun z => SemicirclePhase.phase z.val, SemicirclePhase.continuous_phase.comp continuous_subtype_val⟩
  (calcHom sa h).comp (f.compStarAlgHom' ℂ ℂ)

theorem circleTrace (sa : IsSelfAdjoint x) (h : ‖x‖ ≤ 2) (hw : Standard τ.positiveMap.toLinearMap x)
    (f : C(UnitAddCircle, ℂ)) :
    τ.positiveMap (circle sa h f) = ∫ z : UnitAddCircle, f z := by
  let g : C(ℝ, ℂ) := ⟨fun z => f (SemicirclePhase.phase z),
    f.continuous.comp SemicirclePhase.continuous_phase⟩
  change τ.positiveMap (calcHom sa h (g.restrict (Set.Icc (-2 : ℝ) 2))) = _
  rw [vacuum τ sa h hw, semicircularComplexCalculus_vacuum_restrict,
    ← SemicirclePhase.haar.map_eq, integral_map SemicirclePhase.haar.measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
  rfl

end
end Microstates.WickCalculus
