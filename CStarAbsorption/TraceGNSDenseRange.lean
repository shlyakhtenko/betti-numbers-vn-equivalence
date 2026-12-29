import CStarAbsorption.TraceGNSBoundedRange
import CStarAbsorption.TracialBoundedApproximation

/-! Unrestricted L2-dense state-preserving maps from a faithful GNS closure are onto. -/
namespace CStarAbsorption
open scoped Topology ComplexOrder
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem traceHilbertInclusion_norm_eq_preHilbert (φ : FaithfulTracialState B) (b : B) :
    ‖traceHilbertInclusion (faithfulTraceOfState φ) b‖ =
      ‖tracePreHilbertEquiv (faithfulTraceOfState φ) b‖ :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)
    (E := TracePreHilbert B (faithfulTraceOfState φ))).norm_map _

theorem traceGNSHom_surjective_of_l2_dense (φ : FaithfulTracialState A)
    (ψ : FaithfulTracialState B)
    (g : (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
      →⋆ₐ[ℂ] B)
    (htrace : ∀ a, ψ.positiveMap (g a) =
      inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (a.val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (hdense : ∀ b : B, ∀ ε : ℝ, 0 < ε → ∃ a,
      ‖tracePreHilbertEquiv (faithfulTraceOfState ψ) (g a - b)‖ < ε) :
    Function.Surjective g := by
  let N := operatorBicommutant (traceHilbertRepresentation φ).range
  letI := vonNeumann_norm_isClosed N
  letI := vonNeumannStarOrderedRing N
  let Ω := traceHilbertInclusion (faithfulTraceOfState ψ) 1
  let g' := (traceHilbertRepresentation ψ).comp g
  have ht : ∀ a, inner ℂ Ω (g' a Ω) =
      inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (a.val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) := by
    intro a
    exact (traceHilbertRepresentation_state ψ (g a)).trans (htrace a)
  intro b
  have hc := traceGNS_bounded_range_isClosed φ Ω g' ht (6 * ‖b‖) (by positivity)
  have hm : traceHilbertInclusion (faithfulTraceOfState ψ) b ∈ closure
      {y | ∃ a : N.toStarSubalgebra, ‖a.val‖ ≤ 6 * ‖b‖ ∧ g' a Ω = y} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨a, ha, he⟩ := exists_bounded_approximation_of_l2_dense ψ g hdense b ε hε
    refine ⟨traceHilbertInclusion (faithfulTraceOfState ψ) (g a), ⟨a, ha, ?_⟩, ?_⟩
    · exact (traceHilbertRepresentation_inclusion ψ (g a) 1).trans (by rw [mul_one])
    · rw [dist_comm, dist_eq_norm, ← map_sub, traceHilbertInclusion_norm_eq_preHilbert]
      exact he
  rw [hc.closure_eq] at hm
  obtain ⟨a, _, ha⟩ := hm
  refine ⟨a, traceHilbertInclusion_injective (faithfulTraceOfState ψ) ?_⟩
  exact ((traceHilbertRepresentation_inclusion ψ (g a) 1).trans
    (by rw [mul_one])).symm.trans ha

theorem traceGNSHom_injective (φ : FaithfulTracialState A)
    (ψ : FaithfulTracialState B)
    (g : (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
      →⋆ₐ[ℂ] B)
    (htrace : ∀ a, ψ.positiveMap (g a) =
      inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (a.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))) :
    Function.Injective g := by
  let ξ := traceHilbertInclusion (faithfulTraceOfState φ) 1
  let Ω := traceHilbertInclusion (faithfulTraceOfState ψ) 1
  let g' := (traceHilbertRepresentation ψ).comp g
  have ht : ∀ a, inner ℂ Ω (g' a Ω) = inner ℂ ξ (a.val ξ) := by
    intro a
    exact (traceHilbertRepresentation_state ψ (g a)).trans (htrace a)
  intro a b hab
  have h := vectorStateHom_dist _ ξ Ω g' ht a b
  have he : g' a = g' b := congrArg (traceHilbertRepresentation ψ) hab
  rw [he, dist_self] at h
  apply Subtype.ext
  exact traceGNS_vector_injective φ a.val b.val a.property b.property
    (dist_eq_zero.mp h.symm)

noncomputable def traceGNSHomEquivOfL2Dense (φ : FaithfulTracialState A)
    (ψ : FaithfulTracialState B)
    (g : (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
      →⋆ₐ[ℂ] B)
    (htrace : ∀ a, ψ.positiveMap (g a) =
      inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (a.val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (hdense : ∀ b : B, ∀ ε : ℝ, 0 < ε → ∃ a,
      ‖tracePreHilbertEquiv (faithfulTraceOfState ψ) (g a - b)‖ < ε) :
    (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra ≃⋆ₐ[ℂ] B :=
  StarAlgEquiv.ofBijective g ⟨traceGNSHom_injective φ ψ g htrace,
    traceGNSHom_surjective_of_l2_dense φ ψ g htrace hdense⟩

end CStarAbsorption
