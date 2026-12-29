import CStarAbsorption.FaithfulTracialState
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Bounded left multiplication for the faithful trace Hilbert construction. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem traceState_mul_square_bound (φ : FaithfulTracialState B) (a x : B) :
    (φ.positiveMap (star (a * x) * (a * x))).re ≤
      ‖a‖ ^ 2 * (φ.positiveMap (star x * x)).re := by
  have h := φ.positiveMap.monotone
    (star_left_conjugate_le_conjugate
      (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := a)) x)
  change φ.positiveMap (star x * (star a * a) * x) ≤
    φ.positiveMap (star x * algebraMap ℝ B (‖a‖ ^ 2) * x) at h
  simpa only [star_mul, mul_assoc,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
    one_mul, ← Complex.coe_smul, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
    using (Complex.le_def.mp h).1

theorem tracePreHilbert_mul_norm_le (φ : FaithfulTracialState B) (a x : B) :
    ‖(tracePreHilbertEquiv (faithfulTraceOfState φ)) (a * x)‖ ≤
      ‖a‖ * ‖(tracePreHilbertEquiv (faithfulTraceOfState φ)) x‖ := by
  have h := traceState_mul_square_bound φ a x
  have hn (y : B) : ‖tracePreHilbertEquiv (faithfulTraceOfState φ) y‖ ^ 2 =
      (φ.positiveMap (star y * y)).re :=
    norm_sq_eq_re_inner (𝕜 := ℂ) (tracePreHilbertEquiv (faithfulTraceOfState φ) y)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    (by simpa only [mul_pow, hn] using h)

noncomputable def tracePreLeft (φ : FaithfulTracialState B) (a : B) :
    TracePreHilbert B (faithfulTraceOfState φ) →L[ℂ]
      TracePreHilbert B (faithfulTraceOfState φ) :=
  let e := tracePreHilbertEquiv (faithfulTraceOfState φ)
  (e.toLinearMap.comp ((LinearMap.mul ℂ B a).comp e.symm.toLinearMap)).mkContinuous
    ‖a‖ (fun x => tracePreHilbert_mul_norm_le φ a (e.symm x))

theorem tracePreLeft_apply (φ : FaithfulTracialState B) (a x : B) :
    tracePreLeft φ a (tracePreHilbertEquiv (faithfulTraceOfState φ) x) =
      tracePreHilbertEquiv (faithfulTraceOfState φ) (a * x) := rfl

noncomputable def traceHilbertLeft (φ : FaithfulTracialState B) (a : B) :
    TraceHilbert (faithfulTraceOfState φ) →L[ℂ] TraceHilbert (faithfulTraceOfState φ) :=
  (UniformSpace.Completion.toComplL.comp (tracePreLeft φ a)).extend
    UniformSpace.Completion.toComplL

theorem traceHilbertLeft_inclusion (φ : FaithfulTracialState B) (a x : B) :
    traceHilbertLeft φ a (traceHilbertInclusion (faithfulTraceOfState φ) x) =
      traceHilbertInclusion (faithfulTraceOfState φ) (a * x) := by
  exact ContinuousLinearMap.extend_eq _
    (UniformSpace.Completion.denseRange_coe)
    (UniformSpace.Completion.toComplₗᵢ.isometry.isUniformInducing) _

theorem traceHilbert_operator_ext (φ : FaithfulTracialState B)
    (T R : TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ))
    (h : ∀ x : B, T (traceHilbertInclusion (faithfulTraceOfState φ) x) =
      R (traceHilbertInclusion (faithfulTraceOfState φ) x)) : T = R :=
  DFunLike.coe_injective ((traceHilbertInclusion_dense (faithfulTraceOfState φ)).equalizer
    T.continuous R.continuous (funext h))

theorem traceHilbertLeft_star (φ : FaithfulTracialState B) (a : B) :
    traceHilbertLeft φ (star a) = star (traceHilbertLeft φ a) := by
  refine traceHilbert_operator_ext φ _ _ (fun x =>
    (traceHilbertInclusion_dense (faithfulTraceOfState φ)).eq_of_inner_left ℂ (fun y => ?_))
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    traceHilbertLeft_inclusion, traceHilbertInclusion_inner, star_mul, star_star, mul_assoc]

noncomputable def traceHilbertRepresentation (φ : FaithfulTracialState B) :
    B →⋆ₐ[ℂ] (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)) where
  toFun := traceHilbertLeft φ
  map_zero' := traceHilbert_operator_ext φ _ _ (fun x => by
    simp only [traceHilbertLeft_inclusion, zero_mul, map_zero, ContinuousLinearMap.zero_apply])
  map_one' := traceHilbert_operator_ext φ _ _ (fun x => by
    simp only [traceHilbertLeft_inclusion, one_mul, ContinuousLinearMap.one_apply])
  map_add' a b := traceHilbert_operator_ext φ _ _ (fun x => by
    simp only [traceHilbertLeft_inclusion, add_mul, map_add, ContinuousLinearMap.add_apply])
  map_mul' a b := traceHilbert_operator_ext φ _ _ (fun x => by
    simp only [ContinuousLinearMap.mul_apply, traceHilbertLeft_inclusion, mul_assoc])
  commutes' c := traceHilbert_operator_ext φ _ _ (fun x => by
    simp only [traceHilbertLeft_inclusion, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, map_smul, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply])
  map_star' := traceHilbertLeft_star φ

theorem traceHilbertRepresentation_inclusion (φ : FaithfulTracialState B) (a x : B) :
    traceHilbertRepresentation φ a (traceHilbertInclusion (faithfulTraceOfState φ) x) =
      traceHilbertInclusion (faithfulTraceOfState φ) (a * x) :=
  traceHilbertLeft_inclusion φ a x

theorem traceHilbertRepresentation_injective (φ : FaithfulTracialState B) :
    Function.Injective (traceHilbertRepresentation φ) := by
  intro a b h
  have he := DFunLike.congr_fun h (traceHilbertInclusion (faithfulTraceOfState φ) 1)
  exact traceHilbertInclusion_injective (faithfulTraceOfState φ)
    (by simpa only [traceHilbertRepresentation_inclusion, mul_one] using he)

theorem traceHilbertRepresentation_norm (φ : FaithfulTracialState B) (a : B) :
    ‖traceHilbertRepresentation φ a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map (traceHilbertRepresentation φ)
    (traceHilbertRepresentation_injective φ) a

theorem traceHilbertRepresentation_state (φ : FaithfulTracialState B) (a : B) :
    inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      (traceHilbertRepresentation φ a (traceHilbertInclusion (faithfulTraceOfState φ) 1)) =
        φ.positiveMap a := by
  rw [traceHilbertRepresentation_inclusion, mul_one, traceHilbertInclusion_inner,
    star_one, one_mul]
  rfl

theorem traceHilbert_unit_norm (φ : FaithfulTracialState B) :
    ‖traceHilbertInclusion (faithfulTraceOfState φ) 1‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), traceHilbertInclusion_inner, star_one, one_mul]
  exact (congrArg (fun z : ℂ => Real.sqrt z.re) φ.normalized).trans Real.sqrt_one

theorem traceHilbertRepresentation_cyclic (φ : FaithfulTracialState B) :
    DenseRange (fun a : B => traceHilbertRepresentation φ a
      (traceHilbertInclusion (faithfulTraceOfState φ) 1)) := by
  simpa only [traceHilbertRepresentation_inclusion, mul_one] using
    traceHilbertInclusion_dense (faithfulTraceOfState φ)

end CStarAbsorption
