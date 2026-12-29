import CStarAbsorption.VectorApproximationEstimates

/-! Positive finite error budgets for the GNS approximation passage. -/
namespace CStarAbsorption

theorem vector_budget_product {r s ε : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : r < ε / (s + 1)) : r * s < ε := by
  nlinarith [(lt_div_iff₀ (by positivity : 0 < s + 1)).mp h]

variable {B H : Type*} [CStarAlgebra B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ρ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
  (hcyc : DenseRange (cyclicEvaluation ρ.toAlgHom Ω))
  (α : B ≃⋆ₐ[ℂ] B)
  (hα : ∀ a, inner ℂ Ω (ρ (α a) Ω) = inner ℂ Ω (ρ a Ω))

theorem cyclic_finite_error_lt (T : H →L[ℂ] H) (b : B) (η : ℝ) (hη : 0 < η)
    (hb : ‖(T - ρ b) Ω‖ < η / 4)
    (hclose : ‖α b - b‖ < (η / 4) / (‖Ω‖ + 1)) :
    ‖cyclicAutomorphismUnitary ρ Ω hcyc α hα (T Ω) - T Ω‖ < η :=
  (cyclicAutomorphismUnitary_approximation_error ρ Ω hcyc α hα T b).trans_lt (by
    linarith [vector_budget_product (norm_nonneg (α b - b)) (norm_nonneg Ω) hclose])

theorem represented_target_error_le (Z : H →L[ℂ] H) (b c : B) :
    ‖(ρ b - Z) Ω‖ ≤ ‖b - c‖ * ‖Ω‖ + ‖(Z - ρ c) Ω‖ :=
  (norm_sub_le_norm_sub_add_norm_sub (ρ b Ω) (ρ c Ω) (Z Ω)).trans
    (add_le_add
      (show ‖ρ b Ω - ρ c Ω‖ ≤ ‖b - c‖ * ‖Ω‖ from by
        simpa only [map_sub, ContinuousLinearMap.sub_apply] using
          represented_vector_norm_le ρ Ω (b - c))
      (le_of_eq (norm_sub_rev (ρ c Ω) (Z Ω))))

theorem represented_target_error_lt (Z : H →L[ℂ] H) (b c : B) (ε : ℝ)
    (hc : ‖(Z - ρ c) Ω‖ < ε / 2)
    (hb : ‖b - c‖ < (ε / 2) / (‖Ω‖ + 1)) : ‖(ρ b - Z) Ω‖ < ε :=
  (represented_target_error_le ρ Ω Z b c).trans_lt (by
    linarith [vector_budget_product (norm_nonneg (b - c)) (norm_nonneg Ω) hb])

end CStarAbsorption
