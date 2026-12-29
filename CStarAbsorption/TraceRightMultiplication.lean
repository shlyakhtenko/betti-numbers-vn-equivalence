import CStarAbsorption.TraceLeftMultiplication

/-! Bounded right multiplication on the faithful trace Hilbert space. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem tracePreHilbert_star_norm (φ : FaithfulTracialState B) (x : B) :
    ‖tracePreHilbertEquiv (faithfulTraceOfState φ) (star x)‖ =
      ‖tracePreHilbertEquiv (faithfulTraceOfState φ) x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  change Real.sqrt (φ.positiveMap (star (star x) * star x)).re =
    Real.sqrt (φ.positiveMap (star x * x)).re
  rw [star_star, φ.tracial x (star x)]

theorem tracePreHilbert_right_mul_norm_le (φ : FaithfulTracialState B) (a x : B) :
    ‖tracePreHilbertEquiv (faithfulTraceOfState φ) (x * a)‖ ≤
      ‖a‖ * ‖tracePreHilbertEquiv (faithfulTraceOfState φ) x‖ := by
  have h := tracePreHilbert_mul_norm_le φ (star a) (star x)
  rw [← star_mul, tracePreHilbert_star_norm, norm_star, tracePreHilbert_star_norm] at h
  exact h

noncomputable def tracePreRight (φ : FaithfulTracialState B) (a : B) :
    TracePreHilbert B (faithfulTraceOfState φ) →L[ℂ]
      TracePreHilbert B (faithfulTraceOfState φ) :=
  let e := tracePreHilbertEquiv (faithfulTraceOfState φ)
  (e.toLinearMap.comp (((LinearMap.mul ℂ B).flip a).comp e.symm.toLinearMap)).mkContinuous
    ‖a‖ (fun x => tracePreHilbert_right_mul_norm_le φ a (e.symm x))

noncomputable def traceHilbertRight (φ : FaithfulTracialState B) (a : B) :
    TraceHilbert (faithfulTraceOfState φ) →L[ℂ] TraceHilbert (faithfulTraceOfState φ) :=
  (UniformSpace.Completion.toComplL.comp (tracePreRight φ a)).extend
    UniformSpace.Completion.toComplL

theorem traceHilbertRight_inclusion (φ : FaithfulTracialState B) (a x : B) :
    traceHilbertRight φ a (traceHilbertInclusion (faithfulTraceOfState φ) x) =
      traceHilbertInclusion (faithfulTraceOfState φ) (x * a) := by
  exact ContinuousLinearMap.extend_eq _
    UniformSpace.Completion.denseRange_coe
    UniformSpace.Completion.toComplₗᵢ.isometry.isUniformInducing _

theorem traceHilbertLeft_right_commute (φ : FaithfulTracialState B) (a b : B) :
    traceHilbertRepresentation φ a * traceHilbertRight φ b =
      traceHilbertRight φ b * traceHilbertRepresentation φ a := by
  apply traceHilbert_operator_ext φ
  intro x
  simp only [ContinuousLinearMap.mul_apply, traceHilbertRepresentation_inclusion,
    traceHilbertRight_inclusion, mul_assoc]

theorem traceHilbertRight_cyclic (φ : FaithfulTracialState B) :
    DenseRange (fun a : B => traceHilbertRight φ a
      (traceHilbertInclusion (faithfulTraceOfState φ) 1)) := by
  simpa only [traceHilbertRight_inclusion, one_mul] using
    traceHilbertInclusion_dense (faithfulTraceOfState φ)

end CStarAbsorption
