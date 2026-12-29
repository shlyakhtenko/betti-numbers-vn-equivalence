import CStarAbsorption.TraceGNSBoundedRange
import CStarAbsorption.TraceGNSBoundedApproximation
import CStarAbsorption.TracialBoundedApproximation
import CStarAbsorption.TraceSubalgebraProjection

/-! Vector identities from right commutation, without left bicommutant membership. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem rightCommuting_adjoint_vector (φ : FaithfulTracialState B)
    (T : TraceHilbert (faithfulTraceOfState φ) →L[ℂ] TraceHilbert (faithfulTraceOfState φ))
    (hT : ∀ a, traceHilbertRight φ a * T = T * traceHilbertRight φ a) :
    star T (traceHilbertInclusion (faithfulTraceOfState φ) 1) =
      traceConjugation φ (T (traceHilbertInclusion (faithfulTraceOfState φ) 1)) := by
  apply (traceHilbertInclusion_dense (faithfulTraceOfState φ)).eq_of_inner_left ℂ
  intro a
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    traceConjugation_inner_symm, traceConjugation_inclusion]
  have hc := hT a
  have he := congrArg (fun R => R (traceHilbertInclusion (faithfulTraceOfState φ) 1)) hc
  simp only [ContinuousLinearMap.mul_apply, traceHilbertRight_inclusion, one_mul] at he
  rw [← he]
  exact traceHilbertRight_vector_coefficient φ a _

theorem rightCommuting_vector_tracial (φ : FaithfulTracialState B)
    (S T : TraceHilbert (faithfulTraceOfState φ) →L[ℂ] TraceHilbert (faithfulTraceOfState φ))
    (hS : ∀ a, traceHilbertRight φ a * S = S * traceHilbertRight φ a)
    (hT : ∀ a, traceHilbertRight φ a * T = T * traceHilbertRight φ a) :
    inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      ((S * T) (traceHilbertInclusion (faithfulTraceOfState φ) 1)) =
    inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      ((T * S) (traceHilbertInclusion (faithfulTraceOfState φ) 1)) := by
  let Ω := traceHilbertInclusion (faithfulTraceOfState φ) 1
  calc
    inner ℂ Ω ((S * T) Ω) = inner ℂ (star S Ω) (T Ω) :=
      (ContinuousLinearMap.adjoint_inner_left S (T Ω) Ω).symm
    _ = inner ℂ (star T Ω) (S Ω) := by
      rw [rightCommuting_adjoint_vector φ S hS, rightCommuting_adjoint_vector φ T hT]
      exact traceConjugation_inner_symm φ _ _
    _ = inner ℂ Ω ((T * S) Ω) := ContinuousLinearMap.adjoint_inner_left T (S Ω) Ω


noncomputable def traceRightCommutant (φ : FaithfulTracialState B) :
    VonNeumannAlgebra (TraceHilbert (faithfulTraceOfState φ)) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range (traceHilbertRight φ))
  centralizer_centralizer' := by simp

theorem traceRightCommutant_mem (φ : FaithfulTracialState B)
    (T : TraceHilbert (faithfulTraceOfState φ) →L[ℂ] TraceHilbert (faithfulTraceOfState φ)) :
    T ∈ traceRightCommutant φ ↔ ∀ a, traceHilbertRight φ a * T = T * traceHilbertRight φ a := by
  change T ∈ StarSubalgebra.centralizer ℂ (Set.range (traceHilbertRight φ)) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  simpa only [Set.forall_mem_range, ← traceHilbertRight_star] using
    (show (∀ a, traceHilbertRight φ a * T = T * traceHilbertRight φ a ∧
      traceHilbertRight φ (star a) * T = T * traceHilbertRight φ (star a)) ↔
      (∀ a, traceHilbertRight φ a * T = T * traceHilbertRight φ a) from
      ⟨fun h a => (h a).1, fun h a => ⟨h a, h (star a)⟩⟩)

theorem rightCommuting_vector_injective (φ : FaithfulTracialState B)
    (S T : TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ))
    (hS : ∀ a, traceHilbertRight φ a * S = S * traceHilbertRight φ a)
    (hT : ∀ a, traceHilbertRight φ a * T = T * traceHilbertRight φ a)
    (h : S (traceHilbertInclusion (faithfulTraceOfState φ) 1) =
      T (traceHilbertInclusion (faithfulTraceOfState φ) 1)) : S = T := by
  apply DFunLike.coe_injective
  apply (traceHilbertRight_cyclic φ).equalizer S.continuous T.continuous
  funext a
  have hs := congrArg (fun R => R (traceHilbertInclusion (faithfulTraceOfState φ) 1))
    (hS a)
  have ht := congrArg (fun R => R (traceHilbertInclusion (faithfulTraceOfState φ) 1))
    (hT a)
  exact hs.symm.trans ((congrArg (traceHilbertRight φ a) h).trans ht)

noncomputable def traceRightCommutantPositiveMap (φ : FaithfulTracialState B) :
    (traceRightCommutant φ).toStarSubalgebra →ₚ[ℂ] ℂ where
  toFun a := inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
    (a.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))
  map_add' a b := inner_add_right _ _ _
  map_smul' c a := inner_smul_right _ _ _
  monotone' := by
    intro a b hab
    have h := ((ContinuousLinearMap.le_def a.val b.val).mp hab).inner_nonneg_right
      (traceHilbertInclusion (faithfulTraceOfState φ) 1)
    simpa only [ContinuousLinearMap.sub_apply, inner_sub_right, sub_nonneg] using h

noncomputable def traceRightCommutantState (φ : FaithfulTracialState B) :
    let N := traceRightCommutant φ
    letI := vonNeumann_norm_isClosed N
    letI := vonNeumannStarOrderedRing N
    FaithfulTracialState N.toStarSubalgebra := by
  let N := traceRightCommutant φ
  letI := vonNeumann_norm_isClosed N
  letI := vonNeumannStarOrderedRing N
  refine { positiveMap := traceRightCommutantPositiveMap φ
           normalized := ?_
           faithful := ?_
           tracial := fun a b => rightCommuting_vector_tracial φ a.val b.val
             ((traceRightCommutant_mem φ a.val).mp a.property)
             ((traceRightCommutant_mem φ b.val).mp b.property) }
  · change inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      (traceHilbertInclusion (faithfulTraceOfState φ) 1) = 1
    simp [inner_self_eq_norm_sq_to_K, traceHilbert_unit_norm]
  · intro a ha
    change inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      ((star a.val * a.val) (traceHilbertInclusion (faithfulTraceOfState φ) 1)) = 0 at ha
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero] at ha
    apply Subtype.ext
    exact rightCommuting_vector_injective φ a.val 0
      ((traceRightCommutant_mem φ a.val).mp a.property)
      (fun b => by simp)
      (by simpa only [ContinuousLinearMap.zero_apply] using ha)

noncomputable def traceRightCommutantInclusion (τ : FaithfulTracialState B) :
    B →⋆ₐ[ℂ] (traceRightCommutant τ).toStarSubalgebra :=
  (traceHilbertRepresentation τ).codRestrict _ (fun a => (traceRightCommutant_mem τ _).mpr
      (fun b => (traceHilbertLeft_right_commute τ a b).symm))

set_option maxHeartbeats 800000 in
theorem traceRightCommutant_exists_bounded_approximation (τ : FaithfulTracialState B)
    (T : (traceRightCommutant τ).toStarSubalgebra)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : B, ‖a‖ ≤ 6 * ‖T.val‖ ∧
      ‖(traceHilbertRepresentation τ a - T.val)
        (traceHilbertInclusion (faithfulTraceOfState τ) 1)‖ < ε := by
  let M := traceRightCommutant τ
  letI := vonNeumann_norm_isClosed M
  letI := vonNeumannStarOrderedRing M
  let ψ := traceRightCommutantState τ
  let Ω := traceHilbertInclusion (faithfulTraceOfState τ) 1
  have hn (b : M.toStarSubalgebra) :
      ‖tracePreHilbertEquiv (faithfulTraceOfState ψ) b‖ = ‖b.val Ω‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    change Real.sqrt (inner ℂ Ω ((star b.val * b.val) Ω)).re =
      Real.sqrt (inner ℂ (b.val Ω) (b.val Ω)).re
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hdense : ∀ b : M.toStarSubalgebra, ∀ δ : ℝ, 0 < δ → ∃ a : B,
      ‖tracePreHilbertEquiv (faithfulTraceOfState ψ) (traceRightCommutantInclusion τ a - b)‖ < δ := by
    intro b δ hδ
    obtain ⟨a, ha⟩ := (traceHilbertInclusion_dense (faithfulTraceOfState τ)).exists_dist_lt
      (b.val Ω) hδ
    refine ⟨a, ?_⟩
    rw [hn]
    change ‖(traceHilbertRepresentation τ a - b.val) Ω‖ < δ
    simpa only [Ω, ContinuousLinearMap.sub_apply, traceHilbertRepresentation_inclusion,
      mul_one, dist_eq_norm, norm_sub_rev] using ha
  obtain ⟨a, ha, he⟩ := exists_bounded_approximation_of_l2_dense ψ
    (traceRightCommutantInclusion τ) hdense T ε hε
  exact ⟨a, ha, by simpa only [hn] using he⟩

theorem traceRightCommutant_le_bicommutant (φ : FaithfulTracialState B)
    (T : TraceHilbert (faithfulTraceOfState φ) →L[ℂ] TraceHilbert (faithfulTraceOfState φ))
    (hT : T ∈ traceRightCommutant φ) :
    T ∈ operatorBicommutant (traceHilbertRepresentation φ).range := by
  let N := operatorBicommutant (traceHilbertRepresentation φ).range
  let Ω := traceHilbertInclusion (faithfulTraceOfState φ) 1
  let g := N.toStarSubalgebra.subtype
  have hc := traceGNS_bounded_range_isClosed φ Ω g (fun a => rfl)
    (6 * ‖T‖) (by positivity)
  have hm : T Ω ∈ closure
      {y | ∃ a : N.toStarSubalgebra, ‖a.val‖ ≤ 6 * ‖T‖ ∧ g a Ω = y} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨a, ha, he⟩ := traceRightCommutant_exists_bounded_approximation φ ⟨T, hT⟩ ε hε
    refine ⟨traceHilbertRepresentation φ a Ω,
      ⟨⟨traceHilbertRepresentation φ a, traceHilbertRepresentation_mem_closure φ a⟩, ?_, rfl⟩, ?_⟩
    · exact (traceHilbertRepresentation_norm φ a).le.trans ha
    · rw [dist_eq_norm, norm_sub_rev]
      exact he
  rw [hc.closure_eq] at hm
  obtain ⟨a, _, ha⟩ := hm
  have he : a.val = T := by
    apply rightCommuting_vector_injective φ a.val T _
      ((traceRightCommutant_mem φ T).mp hT) ha
    intro b
    have h := a.property
    change a.val ∈ (operatorBicommutant (traceHilbertRepresentation φ).range : Set _) at h
    rw [operatorBicommutant_coe] at h
    exact h (traceHilbertRight φ b) (traceHilbertRight_mem_centralizer φ b)
  exact he ▸ a.property

theorem traceRightCommutant_eq_bicommutant (φ : FaithfulTracialState B) :
    traceRightCommutant φ = operatorBicommutant (traceHilbertRepresentation φ).range := by
  ext T
  constructor
  · exact traceRightCommutant_le_bicommutant φ T
  · intro hT
    apply (traceRightCommutant_mem φ T).mpr
    intro a
    change T ∈ (operatorBicommutant (traceHilbertRepresentation φ).range : Set _) at hT
    rw [operatorBicommutant_coe] at hT
    exact hT (traceHilbertRight φ a) (traceHilbertRight_mem_centralizer φ a)

end CStarAbsorption
