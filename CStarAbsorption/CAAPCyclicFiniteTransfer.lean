import CStarAbsorption.VectorApproximationBudgets
import CStarAbsorption.BicommutantVectorApproximation
import CStarAbsorption.NormCAAP

/-! Finite cyclic-vector approximation obtained from actual CAAP witnesses. -/
namespace CStarAbsorption
variable {B H : Type*} [CStarAlgebra B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 800000 in
theorem caap_cyclic_finite_transfer
    (ρ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (hcyc : DenseRange (cyclicEvaluation ρ.toAlgHom Ω))
    (A Q E : StarSubalgebra ℂ B)
    (h : RelativeNormCAAPWithImplementation (fun a => inner ℂ Ω (ρ a Ω)) A Q E)
    (F : Set (H →L[ℂ] H)) (hF : F.Finite)
    (hFA : F ⊆ Set.centralizer (Set.centralizer (ρ '' (A : Set B))))
    (Z : H →L[ℂ] H) (η ε κ : ℝ) (hη : 0 < η) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ α : B ≃⋆ₐ[ℂ] B,
    ∃ hα : ∀ a, inner ℂ Ω (ρ (α a) Ω) = inner ℂ Ω (ρ a Ω), ∃ U : B,
      Set.EqOn α id Q ∧
      (∀ T ∈ F, ‖cyclicAutomorphismUnitary ρ Ω hcyc α hα (T Ω) - T Ω‖ < η) ∧
      (∃ b ∈ A, ‖(ρ (α b) - Z) Ω‖ < ε) ∧
      star U * U = 1 ∧ U * star U = 1 ∧ ‖U - 1‖ < κ ∧
      Set.EqOn α (fun b => U * b * star U) E :=
  match represented_bicommutant_finite_vector_approximation ρ A Ω F hF hFA
    (η / 4) (by positivity) with
  | ⟨G, hG, hGA, hGF⟩ =>
    match Metric.mem_closure_iff.mp (hcyc (Z Ω)) (ε / 2) (by positivity) with
    | ⟨x, ⟨c, hc⟩, hxc⟩ =>
      match h G hG hGA c ((η / 4) / (‖Ω‖ + 1)) ((ε / 2) / (‖Ω‖ + 1)) κ
        (by positivity) (by positivity) hκ with
      | ⟨α, U, hα, hfix, hclose, ⟨b, hb, hhit⟩, hU, hU', hsmall, hinner⟩ =>
        ⟨α, hα, U, hfix,
          (fun T hT => match hGF T hT with
            | ⟨a, ha, hnear⟩ => cyclic_finite_error_lt ρ Ω hcyc α hα T a η hη hnear (hclose a ha)),
          ⟨b, hb, represented_target_error_lt ρ Ω Z (α b) c ε
            (by simpa only [← hc, dist_eq_norm, ContinuousLinearMap.sub_apply] using hxc)
            hhit⟩,
          hU, hU', hsmall, hinner⟩

end CStarAbsorption
