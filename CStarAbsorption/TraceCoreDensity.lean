import CStarAbsorption.TraceRealizationComparison

/-! # Density of a norm-dense algebraic core in the trace Hilbert completion -/
namespace CStarAbsorption

open Filter Topology
open scoped TensorProduct

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [StarRing B]
  [StarModule ℂ B] [ContinuousStar B]

theorem traceHilbertInclusion_continuous (τ : FaithfulTraceData B)
    (hτ : Continuous τ.functional) : Continuous (traceHilbertInclusion τ) := by
  apply continuous_of_continuousAt_zero (traceHilbertInclusion τ)
  change Tendsto (traceHilbertInclusion τ) (𝓝 0) (𝓝 (traceHilbertInclusion τ 0))
  rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have hn : Continuous (fun b : B => ‖traceHilbertInclusion τ b‖) := by
    have h := Real.continuous_sqrt.comp
      (Complex.continuous_re.comp (hτ.comp (continuous_star.mul continuous_id)))
    simpa only [norm_eq_sqrt_re_inner (𝕜 := ℂ), traceHilbertInclusion_inner] using h
  simpa only [map_zero, norm_zero] using hn.tendsto 0

noncomputable def restrictFaithfulTrace (τ : FaithfulTraceData B) (S : StarSubalgebra ℂ B) :
    FaithfulTraceData S where
  functional := τ.functional.comp S.subtype.toLinearMap
  star_preserving a := τ.star_preserving a
  positive a := τ.positive a
  faithful a h := Subtype.ext (τ.faithful a h)
  tracial a b := τ.tracial a b

noncomputable def coreTraceInclusion (τ : FaithfulTraceData B) (S : StarSubalgebra ℂ B) :
    S →ₗ[ℂ] TraceHilbert τ := (traceHilbertInclusion τ).comp S.subtype.toLinearMap

omit [ContinuousStar B] in
theorem coreTraceInclusion_injective (τ : FaithfulTraceData B) (S : StarSubalgebra ℂ B) :
    Function.Injective (coreTraceInclusion τ S) :=
  (traceHilbertInclusion_injective τ).comp Subtype.val_injective

omit [ContinuousStar B] in
theorem coreTraceInclusion_inner (τ : FaithfulTraceData B) (S : StarSubalgebra ℂ B) (a b : S) :
    inner ℂ (coreTraceInclusion τ S a) (coreTraceInclusion τ S b) =
      (restrictFaithfulTrace τ S).functional (star a * b) :=
  traceHilbertInclusion_inner τ a b

theorem coreTraceInclusion_dense (τ : FaithfulTraceData B) (hτ : Continuous τ.functional)
    (S : StarSubalgebra ℂ B) (hS : Dense (S : Set B)) : DenseRange (coreTraceInclusion τ S) := by
  exact (traceHilbertInclusion_dense τ).comp hS.denseRange_val
    (traceHilbertInclusion_continuous τ hτ)

noncomputable def coreTraceComparison (τ : FaithfulTraceData B) (hτ : Continuous τ.functional)
    (S : StarSubalgebra ℂ B) (hS : Dense (S : Set B)) :
    TraceHilbert (restrictFaithfulTrace τ S) ≃ₗᵢ[ℂ] TraceHilbert τ :=
  traceRealizationComparison (restrictFaithfulTrace τ S) (coreTraceInclusion τ S)
    (coreTraceInclusion_dense τ hτ S hS) (coreTraceInclusion_inner τ S)

theorem coreTraceComparison_apply (τ : FaithfulTraceData B) (hτ : Continuous τ.functional)
    (S : StarSubalgebra ℂ B) (hS : Dense (S : Set B)) (a : S) :
    coreTraceComparison τ hτ S hS (traceHilbertInclusion (restrictFaithfulTrace τ S) a) =
      traceHilbertInclusion τ (a : B) :=
  traceRealizationComparison_apply (restrictFaithfulTrace τ S) (coreTraceInclusion τ S)
    (coreTraceInclusion_dense τ hτ S hS) (coreTraceInclusion_inner τ S) a

noncomputable def ambientCoreDerivation (τ : FaithfulTraceData B) (S : StarSubalgebra ℂ B)
    (δ : CoarseDerivation S) : TraceHilbert τ →ₗ.[ℂ]
      UniformSpace.Completion (TraceHilbert τ ⊗[ℂ] TraceHilbert τ) :=
  coarseHilbertOperator δ (coreTraceInclusion τ S) (coreTraceInclusion_injective τ S)
    (coarseHilbertRealization (coreTraceInclusion τ S))

theorem ambientCoreDerivation_closable (τ : FaithfulTraceData B) (hτ : Continuous τ.functional)
    (S : StarSubalgebra ℂ B) (hS : Dense (S : Set B))
    (δ : CoarseDerivation S) (hδ : coarseDerivationIsReal S δ) (ξ : S)
    (hξ : IsCoarseConjugateVariable S (restrictFaithfulTrace τ S).functional δ ξ) :
    (ambientCoreDerivation τ S δ).IsClosable := by
  exact coarseRealized_closable (restrictFaithfulTrace τ S).functional
    (restrictFaithfulTrace τ S).tracial (restrictFaithfulTrace τ S).star_preserving δ hδ ξ hξ
    (coreTraceInclusion τ S) (coreTraceInclusion_injective τ S)
    (coreTraceInclusion_dense τ hτ S hS) (coreTraceInclusion_inner τ S)

theorem ambientCoreDerivation_adjointCore_le (τ : FaithfulTraceData B)
    (hτ : Continuous τ.functional) (S : StarSubalgebra ℂ B) (hS : Dense (S : Set B))
    (δ : CoarseDerivation S) (hδ : coarseDerivationIsReal S δ) (ξ : S)
    (hξ : IsCoarseConjugateVariable S (restrictFaithfulTrace τ S).functional δ ξ) :
    coarseHilbertAdjointCore (restrictFaithfulTrace τ S).functional δ ξ (coreTraceInclusion τ S)
      (coarseHilbertRealization (coreTraceInclusion τ S))
      (coarseHilbertRealization_injective _ (coreTraceInclusion_injective τ S)) ≤
      (ambientCoreDerivation τ S δ).adjoint := by
  exact coarseRealized_adjointCore_le (restrictFaithfulTrace τ S).functional
    (restrictFaithfulTrace τ S).tracial (restrictFaithfulTrace τ S).star_preserving δ hδ ξ hξ
    (coreTraceInclusion τ S) (coreTraceInclusion_injective τ S)
    (coreTraceInclusion_dense τ hτ S hS) (coreTraceInclusion_inner τ S)

end CStarAbsorption
