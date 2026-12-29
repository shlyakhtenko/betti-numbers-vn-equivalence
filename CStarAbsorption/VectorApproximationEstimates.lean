import CStarAbsorption.CyclicGNSAutomorphism

/-! Error estimates for transferring finite approximation to a vector-state completion. -/
namespace CStarAbsorption
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem linearIsometryEquiv_approximation_error (W : H ≃ₗᵢ[ℂ] H) (x y : H) :
    ‖W x - x‖ ≤ 2 * ‖x - y‖ + ‖W y - y‖ := by
  simpa only [← map_sub W, W.norm_map, norm_sub_rev y x, two_mul,
    add_assoc, add_left_comm, add_comm] using
    (show ‖W x - x‖ ≤ ‖W x - W y‖ + (‖W y - y‖ + ‖y - x‖) from
      (norm_sub_le_norm_sub_add_norm_sub (W x) (W y) x).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub (W y) y x)))

theorem represented_vector_norm_le {B : Type*} [CStarAlgebra B]
    (ρ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) (b : B) :
    ‖ρ b Ω‖ ≤ ‖b‖ * ‖Ω‖ :=
  ((ρ b).le_opNorm Ω).trans
    (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le ρ b) (norm_nonneg Ω))

variable {B : Type*} [CStarAlgebra B]
  (ρ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
  (hcyc : DenseRange (cyclicEvaluation ρ.toAlgHom Ω))
  (α : B ≃⋆ₐ[ℂ] B)
  (hα : ∀ a, inner ℂ Ω (ρ (α a) Ω) = inner ℂ Ω (ρ a Ω))

theorem cyclicAutomorphismUnitary_apply_cyclicVector (b : B) :
    cyclicAutomorphismUnitary ρ Ω hcyc α hα (ρ b Ω) = ρ (α b) Ω :=
  cyclicComparison_evaluation α ρ.toAlgHom ρ.toAlgHom Ω Ω hcyc hcyc
    (cyclicComparison_inner_of_state α Ω Ω ρ ρ hα) b

theorem cyclicAutomorphismUnitary_generator_error (b : B) :
    ‖cyclicAutomorphismUnitary ρ Ω hcyc α hα (ρ b Ω) - ρ b Ω‖ ≤
      ‖α b - b‖ * ‖Ω‖ := by
  simpa only [cyclicAutomorphismUnitary_apply_cyclicVector, map_sub,
    ContinuousLinearMap.sub_apply] using represented_vector_norm_le ρ Ω (α b - b)

theorem cyclicAutomorphismUnitary_approximation_error (T : H →L[ℂ] H) (b : B) :
    ‖cyclicAutomorphismUnitary ρ Ω hcyc α hα (T Ω) - T Ω‖ ≤
      2 * ‖(T - ρ b) Ω‖ + ‖α b - b‖ * ‖Ω‖ :=
  (linearIsometryEquiv_approximation_error
    (cyclicAutomorphismUnitary ρ Ω hcyc α hα) (T Ω) (ρ b Ω)).trans
    (add_le_add le_rfl (cyclicAutomorphismUnitary_generator_error ρ Ω hcyc α hα b))

end CStarAbsorption
