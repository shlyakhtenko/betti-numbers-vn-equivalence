import CStarAbsorption.TraceHilbertSpace

/-! # Reality and the Hilbert adjoint characterization of conjugate variables -/
namespace CStarAbsorption

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

omit [StarModule ℂ A] in
theorem trace_mul_separates (τ : FaithfulTraceData A) (a b : A)
    (h : ∀ z, τ.functional (a * z) = τ.functional (b * z)) : a = b := by
  apply sub_eq_zero.mp
  apply τ.faithful
  rw [τ.tracial, sub_mul, map_sub, h, sub_self]

theorem coarseIntegration_star (τ : FaithfulTraceData A)
    (δ : CoarseDerivation A) (hδ : coarseDerivationIsReal A δ)
    (ξ : A) (hξ : ∀ b, τ.functional (ξ * b) = coarseTrace A τ.functional (δ.toLinearMap b))
    (b : A) : τ.functional (star ξ * b) = coarseTrace A τ.functional (δ.toLinearMap b) := by
  have h := congrArg star (hξ (star b))
  rw [← τ.star_preserving, star_mul, star_star, hδ b,
    coarseTrace_dagger A τ.functional τ.star_preserving, star_star] at h
  exact (τ.tracial (star ξ) b).trans h

theorem coarseIntegration_selfadjoint (τ : FaithfulTraceData A)
    (δ : CoarseDerivation A) (hδ : coarseDerivationIsReal A δ)
    (ξ : A) (hξ : ∀ b, τ.functional (ξ * b) = coarseTrace A τ.functional (δ.toLinearMap b)) :
    star ξ = ξ := by
  apply trace_mul_separates τ
  intro b
  rw [coarseIntegration_star τ δ hδ ξ hξ, hξ]

theorem traceCoarseOperator_dense (τ : FaithfulTraceData A) (δ : CoarseDerivation A) :
    Dense ((traceCoarseOperator τ δ).domain : Set (TraceHilbert τ)) :=
  coreOperator_dense_domain (traceHilbertInclusion τ) (traceHilbertInclusion_injective τ)
    _ (traceHilbertInclusion_dense τ)

theorem traceCoarseOperator_apply (τ : FaithfulTraceData A) (δ : CoarseDerivation A) (b : A) :
    traceCoarseOperator τ δ
      ((LinearEquiv.ofInjective (traceHilbertInclusion τ) (traceHilbertInclusion_injective τ)) b) =
      coarseHilbertRealization (traceHilbertInclusion τ) (δ.toLinearMap b) :=
  coreOperator_apply _ _ _ b

theorem conjugateVariable_of_adjoint_one (τ : FaithfulTraceData A)
    (δ : CoarseDerivation A) (hδ : coarseDerivationIsReal A δ) (ξ : A)
    (hdom : coarseHilbertRealization (traceHilbertInclusion τ) 1 ∈
      (traceCoarseOperator τ δ).adjoint.domain)
    (hvalue : (traceCoarseOperator τ δ).adjoint
      ⟨coarseHilbertRealization (traceHilbertInclusion τ) 1, hdom⟩ = traceHilbertInclusion τ ξ) :
    IsCoarseConjugateVariable A τ.functional δ ξ := by
  have hint : ∀ b, τ.functional (star ξ * b) = coarseTrace A τ.functional (δ.toLinearMap b) := by
    intro b
    have h := (LinearPMap.adjoint_isFormalAdjoint (traceCoarseOperator_dense τ δ))
      ⟨coarseHilbertRealization (traceHilbertInclusion τ) 1, hdom⟩
      ((LinearEquiv.ofInjective (traceHilbertInclusion τ) (traceHilbertInclusion_injective τ)) b)
    rw [hvalue, traceCoarseOperator_apply] at h
    change inner ℂ (traceHilbertInclusion τ ξ) (traceHilbertInclusion τ b) =
      inner ℂ (coarseHilbertRealization (traceHilbertInclusion τ) 1)
        (coarseHilbertRealization (traceHilbertInclusion τ) (δ.toLinearMap b)) at h
    rw [traceHilbertInclusion_inner,
      coarseHilbertRealization_inner τ.functional τ.tracial _ (traceHilbertInclusion_inner τ)] at h
    simpa only [coarsePair, star_one, one_mul] using h
  have hs : star ξ = ξ := by
    simpa only [star_star] using (coarseIntegration_selfadjoint τ δ hδ (star ξ) hint).symm
  exact ⟨hs, fun b => by simpa only [hs] using hint b⟩

theorem conjugateVariable_pairing_one (τ : FaithfulTraceData A)
    (δ : CoarseDerivation A) (ξ : A) (hξ : IsCoarseConjugateVariable A τ.functional δ ξ)
    (x : (traceCoarseOperator τ δ).domain) :
    inner ℂ (traceHilbertInclusion τ ξ) (x : TraceHilbert τ) =
      inner ℂ (coarseHilbertRealization (traceHilbertInclusion τ) 1)
        (traceCoarseOperator τ δ x) := by
  obtain ⟨b, rfl⟩ :=
    (LinearEquiv.ofInjective (traceHilbertInclusion τ) (traceHilbertInclusion_injective τ)).surjective x
  rw [traceCoarseOperator_apply]
  change inner ℂ (traceHilbertInclusion τ ξ) (traceHilbertInclusion τ b) = _
  rw [traceHilbertInclusion_inner,
    coarseHilbertRealization_inner τ.functional τ.tracial _ (traceHilbertInclusion_inner τ)]
  simpa only [coarsePair, star_one, one_mul, hξ.1] using hξ.2 b

theorem adjoint_one_iff_conjugateVariable (τ : FaithfulTraceData A)
    (δ : CoarseDerivation A) (hδ : coarseDerivationIsReal A δ) (ξ : A) :
    (∃ hdom : coarseHilbertRealization (traceHilbertInclusion τ) 1 ∈
      (traceCoarseOperator τ δ).adjoint.domain,
      (traceCoarseOperator τ δ).adjoint
        ⟨coarseHilbertRealization (traceHilbertInclusion τ) 1, hdom⟩ = traceHilbertInclusion τ ξ) ↔
      IsCoarseConjugateVariable A τ.functional δ ξ := by
  constructor
  · rintro ⟨hdom, hvalue⟩
    exact conjugateVariable_of_adjoint_one τ δ hδ ξ hdom hvalue
  · intro hξ
    have hp := conjugateVariable_pairing_one τ δ ξ hξ
    have hdom := LinearPMap.mem_adjoint_domain_of_exists
      (T := traceCoarseOperator τ δ) _ ⟨traceHilbertInclusion τ ξ, hp⟩
    exact ⟨hdom, LinearPMap.adjoint_apply_eq (traceCoarseOperator_dense τ δ) _ hp⟩

theorem traceCoarseOperator_of_adjoint_one (τ : FaithfulTraceData A)
    (δ : CoarseDerivation A) (hδ : coarseDerivationIsReal A δ) (ξ : A)
    (hdom : coarseHilbertRealization (traceHilbertInclusion τ) 1 ∈
      (traceCoarseOperator τ δ).adjoint.domain)
    (hvalue : (traceCoarseOperator τ δ).adjoint
      ⟨coarseHilbertRealization (traceHilbertInclusion τ) 1, hdom⟩ = traceHilbertInclusion τ ξ) :
    (traceCoarseOperator τ δ).IsClosable ∧
      coarseHilbertAdjointCore τ.functional δ ξ (traceHilbertInclusion τ)
        (coarseHilbertRealization (traceHilbertInclusion τ))
        (coarseHilbertRealization_injective _ (traceHilbertInclusion_injective τ)) ≤
        (traceCoarseOperator τ δ).adjoint := by
  have hc := conjugateVariable_of_adjoint_one τ δ hδ ξ hdom hvalue
  exact ⟨traceCoarseOperator_closable τ δ hδ ξ hc,
    traceCoarseOperator_adjointCore_le τ δ hδ ξ hc⟩

end CStarAbsorption
