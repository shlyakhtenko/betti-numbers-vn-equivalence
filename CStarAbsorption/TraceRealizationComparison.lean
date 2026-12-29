import CStarAbsorption.TraceHilbertSpace

/-! # Identification of the canonical trace completion with another dense realization -/
namespace CStarAbsorption

variable {A H : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem traceRealization_norm (τ : FaithfulTraceData A) (i : A →ₗ[ℂ] H)
    (hinner : ∀ a b, inner ℂ (i a) (i b) = τ.functional (star a * b)) (a : A) :
    ‖i a‖ = ‖traceHilbertInclusion τ a‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hinner,
    traceHilbertInclusion_inner]

noncomputable def traceRealizationComparison (τ : FaithfulTraceData A)
    (i : A →ₗ[ℂ] H) (hdense : DenseRange i)
    (hinner : ∀ a b, inner ℂ (i a) (i b) = τ.functional (star a * b)) :
    TraceHilbert τ ≃ₗᵢ[ℂ] H :=
  (LinearEquiv.refl ℂ A).extendOfIsometry (traceHilbertInclusion τ) i
    (traceHilbertInclusion_dense τ) hdense (traceRealization_norm τ i hinner)

theorem traceRealizationComparison_apply (τ : FaithfulTraceData A)
    (i : A →ₗ[ℂ] H) (hdense : DenseRange i)
    (hinner : ∀ a b, inner ℂ (i a) (i b) = τ.functional (star a * b)) (a : A) :
    traceRealizationComparison τ i hdense hinner (traceHilbertInclusion τ a) = i a :=
  (LinearEquiv.refl ℂ A).extendOfIsometry_eq (traceHilbertInclusion τ) i
    (traceHilbertInclusion_dense τ) hdense (traceRealization_norm τ i hinner) a

end CStarAbsorption
