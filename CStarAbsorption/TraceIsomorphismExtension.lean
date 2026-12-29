import CStarAbsorption.TraceRealizationComparison
import CStarAbsorption.CyclicComparison

/-! # Unitary extension of trace-preserving star-algebra equivalences -/
namespace CStarAbsorption
variable {A B : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]

theorem traceIsomorphism_norm (τ : FaithfulTraceData A) (σ : FaithfulTraceData B)
    (φ : A ≃⋆ₐ[ℂ] B) (hφ : ∀ a, σ.functional (φ a) = τ.functional a) (a : A) :
    ‖traceHilbertInclusion σ (φ a)‖ = ‖traceHilbertInclusion τ a‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ,
    traceHilbertInclusion_inner, traceHilbertInclusion_inner,
    ← map_star, ← map_mul, hφ]

noncomputable def traceIsomorphismHilbertEquiv
    (τ : FaithfulTraceData A) (σ : FaithfulTraceData B)
    (φ : A ≃⋆ₐ[ℂ] B) (hφ : ∀ a, σ.functional (φ a) = τ.functional a) :
    TraceHilbert τ ≃ₗᵢ[ℂ] TraceHilbert σ :=
  φ.toAlgEquiv.toLinearEquiv.extendOfIsometry (traceHilbertInclusion τ) (traceHilbertInclusion σ)
    (traceHilbertInclusion_dense τ) (traceHilbertInclusion_dense σ)
    (traceIsomorphism_norm τ σ φ hφ)

theorem traceIsomorphismHilbertEquiv_apply
    (τ : FaithfulTraceData A) (σ : FaithfulTraceData B)
    (φ : A ≃⋆ₐ[ℂ] B) (hφ : ∀ a, σ.functional (φ a) = τ.functional a) (a : A) :
    traceIsomorphismHilbertEquiv τ σ φ hφ (traceHilbertInclusion τ a) =
      traceHilbertInclusion σ (φ a) :=
  φ.toAlgEquiv.toLinearEquiv.extendOfIsometry_eq (traceHilbertInclusion τ) (traceHilbertInclusion σ)
    (traceHilbertInclusion_dense τ) (traceHilbertInclusion_dense σ)
    (traceIsomorphism_norm τ σ φ hφ) a

theorem traceIsomorphismHilbertEquiv_one
    (τ : FaithfulTraceData A) (σ : FaithfulTraceData B)
    (φ : A ≃⋆ₐ[ℂ] B) (hφ : ∀ a, σ.functional (φ a) = τ.functional a) :
    traceIsomorphismHilbertEquiv τ σ φ hφ (traceHilbertInclusion τ 1) =
      traceHilbertInclusion σ 1 := by
  simpa only [map_one] using traceIsomorphismHilbertEquiv_apply τ σ φ hφ (1 : A)

theorem traceIsomorphismHilbertEquiv_intertwines
    (τ : FaithfulTraceData A) (σ : FaithfulTraceData B)
    (φ : A ≃⋆ₐ[ℂ] B) (hφ : ∀ a, σ.functional (φ a) = τ.functional a)
    (a : A) (P : TraceHilbert τ →L[ℂ] TraceHilbert τ)
    (Q : TraceHilbert σ →L[ℂ] TraceHilbert σ)
    (hP : ∀ b, P (traceHilbertInclusion τ b) = traceHilbertInclusion τ (a * b))
    (hQ : ∀ b, Q (traceHilbertInclusion σ b) = traceHilbertInclusion σ (φ a * b))
    (x : TraceHilbert τ) :
    traceIsomorphismHilbertEquiv τ σ φ hφ (P x) =
      Q (traceIsomorphismHilbertEquiv τ σ φ hφ x) := by
  apply congrFun ((traceHilbertInclusion_dense τ).equalizer
    ((traceIsomorphismHilbertEquiv τ σ φ hφ).continuous.comp P.continuous)
    (Q.continuous.comp (traceIsomorphismHilbertEquiv τ σ φ hφ).continuous) ?_) x
  funext b
  dsimp only [Function.comp_apply]
  rw [hP, traceIsomorphismHilbertEquiv_apply, traceIsomorphismHilbertEquiv_apply, hQ, map_mul]

theorem traceIsomorphismHilbertEquiv_spatial
    (τ : FaithfulTraceData A) (σ : FaithfulTraceData B)
    (φ : A ≃⋆ₐ[ℂ] B) (hφ : ∀ a, σ.functional (φ a) = τ.functional a)
    (a : A) (P : TraceHilbert τ →L[ℂ] TraceHilbert τ)
    (Q : TraceHilbert σ →L[ℂ] TraceHilbert σ)
    (hP : ∀ b, P (traceHilbertInclusion τ b) = traceHilbertInclusion τ (a * b))
    (hQ : ∀ b, Q (traceHilbertInclusion σ b) = traceHilbertInclusion σ (φ a * b)) :
    Q = (traceIsomorphismHilbertEquiv τ σ φ hφ).conjStarAlgEquiv P := by
  apply ContinuousLinearMap.ext
  intro x
  simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.apply_symm_apply] using
    (traceIsomorphismHilbertEquiv_intertwines τ σ φ hφ a P Q hP hQ
      ((traceIsomorphismHilbertEquiv τ σ φ hφ).symm x)).symm

end CStarAbsorption
