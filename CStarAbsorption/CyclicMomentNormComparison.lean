import CStarAbsorption.CyclicComparison

/-! Norm comparison from matching cyclic moments, without an assumed algebraic equivalence. -/
namespace CStarAbsorption
variable {A H K : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : H) (Ξ : K)

theorem cyclic_square_moments_norm
    (hm : ∀ a, inner ℂ Ω (ρ (star a * a) Ω) = inner ℂ Ξ (σ (star a * a) Ξ))
    (a : A) : ‖ρ a Ω‖ = ‖σ a Ξ‖ := by
  have h := hm a
  simp only [map_mul, map_star, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] at h
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), h]

theorem cyclic_vector_norm_operator_le
    (hρ : DenseRange (cyclicEvaluation ρ.toAlgHom Ω))
    (hn : ∀ a, ‖ρ a Ω‖ = ‖σ a Ξ‖) (a : A) : ‖ρ a‖ ≤ ‖σ a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro ξ
  refine hρ.induction_on ξ ?_ ?_
  · exact isClosed_le ((ρ a).continuous.norm) (continuous_const.mul continuous_norm)
  · intro b
    change ‖ρ a (ρ b Ω)‖ ≤ ‖σ a‖ * ‖ρ b Ω‖
    simpa only [← ContinuousLinearMap.mul_apply, ← map_mul, hn] using
      (σ a).le_opNorm (σ b Ξ)

theorem cyclic_square_moments_operator_le
    (hρ : DenseRange (cyclicEvaluation ρ.toAlgHom Ω))
    (hm : ∀ a, inner ℂ Ω (ρ (star a * a) Ω) = inner ℂ Ξ (σ (star a * a) Ξ))
    (a : A) : ‖ρ a‖ ≤ ‖σ a‖ :=
  cyclic_vector_norm_operator_le ρ σ Ω Ξ hρ (cyclic_square_moments_norm ρ σ Ω Ξ hm) a

theorem cyclic_square_moments_operator_norm
    (hρ : DenseRange (cyclicEvaluation ρ.toAlgHom Ω))
    (hσ : DenseRange (cyclicEvaluation σ.toAlgHom Ξ))
    (hm : ∀ a, inner ℂ Ω (ρ (star a * a) Ω) = inner ℂ Ξ (σ (star a * a) Ξ))
    (a : A) : ‖ρ a‖ = ‖σ a‖ :=
  le_antisymm (cyclic_square_moments_operator_le ρ σ Ω Ξ hρ hm a)
    (cyclic_square_moments_operator_le σ ρ Ξ Ω hσ (fun a => (hm a).symm) a)

end CStarAbsorption
