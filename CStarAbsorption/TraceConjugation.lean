import CStarAbsorption.TraceRightMultiplication
import Mathlib.Topology.MetricSpace.Completion

/-! The adjoint operation extends isometrically to the tracial Hilbert space. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

noncomputable def tracePreConjugation (φ : FaithfulTracialState B)
    (x : TracePreHilbert B (faithfulTraceOfState φ)) :
    TracePreHilbert B (faithfulTraceOfState φ) :=
  tracePreHilbertEquiv (faithfulTraceOfState φ)
    (star ((tracePreHilbertEquiv (faithfulTraceOfState φ)).symm x))

theorem tracePreConjugation_isometry (φ : FaithfulTracialState B) :
    Isometry (tracePreConjugation φ) := by
  apply Isometry.of_dist_eq
  intro x y
  let e := tracePreHilbertEquiv (faithfulTraceOfState φ)
  simp only [dist_eq_norm]
  change ‖e (star (e.symm x)) - e (star (e.symm y))‖ = ‖x - y‖
  rw [← map_sub, ← star_sub, tracePreHilbert_star_norm, map_sub,
    e.apply_symm_apply, e.apply_symm_apply]

noncomputable def traceConjugation (φ : FaithfulTracialState B) :
    TraceHilbert (faithfulTraceOfState φ) → TraceHilbert (faithfulTraceOfState φ) :=
  UniformSpace.Completion.map (tracePreConjugation φ)

theorem traceConjugation_isometry (φ : FaithfulTracialState B) :
    Isometry (traceConjugation φ) := (tracePreConjugation_isometry φ).completion_map

theorem traceConjugation_inclusion (φ : FaithfulTracialState B) (a : B) :
    traceConjugation φ (traceHilbertInclusion (faithfulTraceOfState φ) a) =
      traceHilbertInclusion (faithfulTraceOfState φ) (star a) := by
  exact UniformSpace.Completion.map_coe (tracePreConjugation_isometry φ).uniformContinuous _

theorem traceConjugation_zero (φ : FaithfulTracialState B) : traceConjugation φ 0 = 0 := by
  simpa only [map_zero, star_zero] using traceConjugation_inclusion φ 0

theorem traceConjugation_norm (φ : FaithfulTracialState B)
    (x : TraceHilbert (faithfulTraceOfState φ)) : ‖traceConjugation φ x‖ = ‖x‖ := by
  simpa only [traceConjugation_zero, dist_zero_right] using
    (traceConjugation_isometry φ).dist_eq x 0

theorem traceConjugation_inner_symm (φ : FaithfulTracialState B)
    (x y : TraceHilbert (faithfulTraceOfState φ)) :
    inner ℂ (traceConjugation φ x) y = inner ℂ (traceConjugation φ y) x := by
  have hJ := (traceConjugation_isometry φ).continuous
  refine (traceHilbertInclusion_dense (faithfulTraceOfState φ)).induction_on x
    (isClosed_eq (hJ.inner continuous_const) (continuous_const.inner continuous_id)) ?_
  intro a
  refine (traceHilbertInclusion_dense (faithfulTraceOfState φ)).induction_on y
    (isClosed_eq (continuous_const.inner continuous_id) (hJ.inner continuous_const)) ?_
  intro b
  simp only [traceConjugation_inclusion, traceHilbertInclusion_inner, star_star]
  exact φ.tracial a b

end CStarAbsorption
