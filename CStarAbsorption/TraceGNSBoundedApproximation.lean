import CStarAbsorption.TraceGNSState
import CStarAbsorption.TracialBoundedApproximation
import CStarAbsorption.BicommutantVectorApproximation

/-! Uniformly bounded approximation of operators in the actual GNS closure. -/
namespace CStarAbsorption
open scoped Topology ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem traceHilbertRepresentation_mem_closure (τ : FaithfulTracialState B) (a : B) :
    traceHilbertRepresentation τ a ∈ operatorBicommutant (traceHilbertRepresentation τ).range := by
  change traceHilbertRepresentation τ a ∈
    (operatorBicommutant (traceHilbertRepresentation τ).range : Set _)
  rw [operatorBicommutant_coe]
  exact Set.subset_centralizer_centralizer ⟨a, rfl⟩

noncomputable def traceGNSInclusion (τ : FaithfulTracialState B) :
    B →⋆ₐ[ℂ] (operatorBicommutant (traceHilbertRepresentation τ).range).toStarSubalgebra :=
  (traceHilbertRepresentation τ).codRestrict _ (traceHilbertRepresentation_mem_closure τ)

set_option maxHeartbeats 800000 in
theorem traceGNS_exists_bounded_approximation (τ : FaithfulTracialState B)
    (T : (operatorBicommutant (traceHilbertRepresentation τ).range).toStarSubalgebra)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : B, ‖a‖ ≤ 6 * ‖T.val‖ ∧
      ‖(traceHilbertRepresentation τ a - T.val)
        (traceHilbertInclusion (faithfulTraceOfState τ) 1)‖ < ε := by
  let M := operatorBicommutant (traceHilbertRepresentation τ).range
  letI := vonNeumann_norm_isClosed M
  letI := vonNeumannStarOrderedRing M
  let ψ := traceGNSState τ
  let Ω := traceHilbertInclusion (faithfulTraceOfState τ) 1
  have hn (b : M.toStarSubalgebra) :
      ‖tracePreHilbertEquiv (faithfulTraceOfState ψ) b‖ = ‖b.val Ω‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    change Real.sqrt (inner ℂ Ω ((star b.val * b.val) Ω)).re =
      Real.sqrt (inner ℂ (b.val Ω) (b.val Ω)).re
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hdense : ∀ b : M.toStarSubalgebra, ∀ δ : ℝ, 0 < δ → ∃ a : B,
      ‖tracePreHilbertEquiv (faithfulTraceOfState ψ) (traceGNSInclusion τ a - b)‖ < δ := by
    intro b δ hδ
    obtain ⟨a, ha⟩ := (traceHilbertInclusion_dense (faithfulTraceOfState τ)).exists_dist_lt
      (b.val Ω) hδ
    refine ⟨a, ?_⟩
    rw [hn]
    change ‖(traceHilbertRepresentation τ a - b.val) Ω‖ < δ
    simpa only [Ω, ContinuousLinearMap.sub_apply, traceHilbertRepresentation_inclusion,
      mul_one, dist_eq_norm, norm_sub_rev] using ha
  obtain ⟨a, ha, he⟩ := exists_bounded_approximation_of_l2_dense ψ
    (traceGNSInclusion τ) hdense T ε hε
  exact ⟨a, ha, by simpa only [hn] using he⟩

end CStarAbsorption
