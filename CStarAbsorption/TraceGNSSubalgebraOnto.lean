import CStarAbsorption.TraceGNSSubalgebraDenseRange
import CStarAbsorption.TraceGNSState

/-! Dense vector range is surjective onto the actual ambient GNS closure. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

set_option maxHeartbeats 800000 in
theorem traceGNSSubalgebra_onto_of_dense_vectors (φ : FaithfulTracialState B)
    (P : VonNeumannAlgebra (TraceHilbert (faithfulTraceOfState φ)))
    (hP : P.toStarSubalgebra ≤
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (g : P.toStarSubalgebra →⋆ₐ[ℂ]
      (TraceHilbert (faithfulTraceOfState φ) →L[ℂ] TraceHilbert (faithfulTraceOfState φ)))
    (hg : ∀ a, g a ∈ operatorBicommutant (traceHilbertRepresentation φ).range)
    (htrace : ∀ a, inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      (g a (traceHilbertInclusion (faithfulTraceOfState φ) 1)) =
      inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (a.val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (hdense : DenseRange (fun a => g a (traceHilbertInclusion (faithfulTraceOfState φ) 1))) :
    ∀ T, T ∈ operatorBicommutant (traceHilbertRepresentation φ).range → ∃ a, g a = T := by
  let M := operatorBicommutant (traceHilbertRepresentation φ).range
  letI := vonNeumann_norm_isClosed M
  letI := vonNeumannStarOrderedRing M
  let ψ := traceGNSState φ
  let Ω := traceHilbertInclusion (faithfulTraceOfState φ) 1
  let g' : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra := g.codRestrict _ hg
  have hn (b : M.toStarSubalgebra) :
      ‖tracePreHilbertEquiv (faithfulTraceOfState ψ) b‖ = ‖b.val Ω‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    change Real.sqrt (inner ℂ Ω ((star b.val * b.val) Ω)).re =
      Real.sqrt (inner ℂ (b.val Ω) (b.val Ω)).re
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hs : Function.Surjective g' := by
    apply traceGNSSubalgebraHom_surjective_of_l2_dense φ P hP ψ g' htrace
    intro b ε hε
    obtain ⟨v, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (hdense (b.val Ω)) ε hε
    refine ⟨a, ?_⟩
    rw [hn]
    change ‖g a Ω - b.val Ω‖ < ε
    simpa only [dist_eq_norm, norm_sub_rev] using ha
  intro T hT
  obtain ⟨a, ha⟩ := hs ⟨T, hT⟩
  exact ⟨a, congrArg Subtype.val ha⟩

end CStarAbsorption
