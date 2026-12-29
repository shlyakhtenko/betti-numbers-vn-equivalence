import CStarAbsorption.TraceSubalgebraGNS
import CStarAbsorption.TraceGNSSubalgebraRange
import CStarAbsorption.BicommutantInclusion

/-! Ambient von Neumann representatives of projected subalgebra vectors. -/
namespace CStarAbsorption
open scoped Topology ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem traceSubalgebra_projected_distance (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A) (b : S) :
    ‖traceHilbertInclusion (faithfulTraceOfState φ) b.val -
      traceSubalgebraProjection φ S (traceHilbertInclusion (faithfulTraceOfState φ) a)‖ =
    ‖traceHilbertInclusion (restrictFaithfulTrace (faithfulTraceOfState φ) S) b -
      traceSubalgebraTransportedCompression φ S a
        (traceHilbertInclusion (restrictFaithfulTrace (faithfulTraceOfState φ) S) 1)‖ := by
  rw [← (traceSubalgebraGNSEquiv φ S).norm_map]
  simp only [map_sub, ← Submodule.norm_coe, Submodule.coe_sub,
    traceSubalgebraGNSEquiv_inclusion, traceSubalgebraTransportedCompression_unit]
  rfl

set_option maxHeartbeats 800000 in
theorem traceSubalgebra_projected_bounded_approximation (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] (a : A) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : S, ‖b.val‖ ≤ 6 * ‖a‖ ∧
      ‖traceHilbertInclusion (faithfulTraceOfState φ) b.val -
        traceSubalgebraProjection φ S (traceHilbertInclusion (faithfulTraceOfState φ) a)‖ < ε := by
  letI := closedSubalgebraStarOrderedRing S
  obtain ⟨b, hb, he⟩ := traceGNS_exists_bounded_approximation (subalgebraTracialState φ S)
    (traceSubalgebraExpectationOperator φ S a) ε hε
  refine ⟨b, hb.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (traceSubalgebraExpectationOperator_norm_le φ S a)
      (by norm_num)
  · rw [traceSubalgebra_projected_distance]
    simpa only [ContinuousLinearMap.sub_apply, traceHilbertRepresentation_inclusion, mul_one] using he

theorem traceSubalgebra_ambient_representative_exists (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] (a : A) :
    ∃ T : (operatorBicommutant (S.map (traceHilbertRepresentation φ))).toStarSubalgebra,
      ‖T.val‖ ≤ 6 * ‖a‖ ∧
      T.val (traceHilbertInclusion (faithfulTraceOfState φ) 1) =
        traceSubalgebraProjection φ S (traceHilbertInclusion (faithfulTraceOfState φ) a) := by
  let N := operatorBicommutant (S.map (traceHilbertRepresentation φ))
  let Ω := traceHilbertInclusion (faithfulTraceOfState φ) 1
  have hc := traceGNS_subalgebra_bounded_range_isClosed φ N
    (representedBicommutant_le_ambient (traceHilbertRepresentation φ) S)
    Ω N.toStarSubalgebra.subtype (fun b => rfl) (6 * ‖a‖) (by positivity)
  change traceSubalgebraProjection φ S (traceHilbertInclusion (faithfulTraceOfState φ) a) ∈
    {y | ∃ T : N.toStarSubalgebra, ‖T.val‖ ≤ 6 * ‖a‖ ∧ N.toStarSubalgebra.subtype T Ω = y}
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨b, hb, he⟩ := traceSubalgebra_projected_bounded_approximation φ S a ε hε
  refine ⟨traceHilbertInclusion (faithfulTraceOfState φ) b.val,
    ⟨⟨traceHilbertRepresentation φ b.val,
      represented_mem_subalgebra_bicommutant (traceHilbertRepresentation φ) S b.property⟩,
      ?_, ?_⟩, ?_⟩
  · exact (traceHilbertRepresentation_norm φ b.val).le.trans hb
  · exact (traceHilbertRepresentation_inclusion φ b.val 1).trans (by rw [mul_one])
  · rw [dist_eq_norm, norm_sub_rev]
    exact he

theorem representedSubalgebra_vector_injective (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A)
    (T U : (operatorBicommutant (S.map (traceHilbertRepresentation φ))).toStarSubalgebra)
    (h : T.val (traceHilbertInclusion (faithfulTraceOfState φ) 1) =
      U.val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) : T = U :=
  Subtype.ext (traceGNS_vector_injective φ T.val U.val
    (representedBicommutant_le_ambient (traceHilbertRepresentation φ) S T.property)
    (representedBicommutant_le_ambient (traceHilbertRepresentation φ) S U.property) h)

noncomputable def ambientSubalgebraExpectation (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] (a : A) :
    (operatorBicommutant (S.map (traceHilbertRepresentation φ))).toStarSubalgebra :=
  (traceSubalgebra_ambient_representative_exists φ S a).choose

theorem ambientSubalgebraExpectation_norm_le_six (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] (a : A) :
    ‖ambientSubalgebraExpectation φ S a‖ ≤ 6 * ‖a‖ :=
  (traceSubalgebra_ambient_representative_exists φ S a).choose_spec.1

theorem ambientSubalgebraExpectation_vector (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] (a : A) :
    (ambientSubalgebraExpectation φ S a).val
      (traceHilbertInclusion (faithfulTraceOfState φ) 1) =
        traceSubalgebraProjection φ S (traceHilbertInclusion (faithfulTraceOfState φ) a) :=
  (traceSubalgebra_ambient_representative_exists φ S a).choose_spec.2

noncomputable def ambientSubalgebraExpectationLinear (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] :
    A →ₗ[ℂ] (operatorBicommutant (S.map (traceHilbertRepresentation φ))).toStarSubalgebra where
  toFun := ambientSubalgebraExpectation φ S
  map_add' a b := by
    apply representedSubalgebra_vector_injective φ S
    change (ambientSubalgebraExpectation φ S (a + b)).val _ =
      ((ambientSubalgebraExpectation φ S a).val + (ambientSubalgebraExpectation φ S b).val) _
    simp only [ambientSubalgebraExpectation_vector, ContinuousLinearMap.add_apply, map_add]
  map_smul' c a := by
    apply representedSubalgebra_vector_injective φ S
    change (ambientSubalgebraExpectation φ S (c • a)).val _ =
      (c • (ambientSubalgebraExpectation φ S a).val) _
    simp only [ambientSubalgebraExpectation_vector, ContinuousLinearMap.smul_apply, map_smul]

theorem ambientSubalgebraExpectation_fixes (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] {a : A} (ha : a ∈ S) :
    (ambientSubalgebraExpectation φ S a).val = traceHilbertRepresentation φ a := by
  apply traceGNS_vector_injective φ _ _
    (representedBicommutant_le_ambient (traceHilbertRepresentation φ) S
      (ambientSubalgebraExpectation φ S a).property)
    (traceHilbertRepresentation_mem_closure φ a)
  rw [ambientSubalgebraExpectation_vector, traceHilbertRepresentation_inclusion, mul_one,
    traceSubalgebraProjection_fixes φ S ha]

theorem ambientSubalgebraExpectation_trace (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] (a : A) :
    inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      ((ambientSubalgebraExpectation φ S a).val
        (traceHilbertInclusion (faithfulTraceOfState φ) 1)) = φ.positiveMap a := by
  rw [ambientSubalgebraExpectation_vector, traceSubalgebraProjection_trace]

theorem ambientSubalgebraExpectation_mul_left (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] {b : A} (hb : b ∈ S) (a : A) :
    ambientSubalgebraExpectation φ S (b * a) =
      ⟨traceHilbertRepresentation φ b,
        represented_mem_subalgebra_bicommutant (traceHilbertRepresentation φ) S hb⟩ *
          ambientSubalgebraExpectation φ S a := by
  apply representedSubalgebra_vector_injective φ S
  change (ambientSubalgebraExpectation φ S (b * a)).val _ =
    (traceHilbertRepresentation φ b * (ambientSubalgebraExpectation φ S a).val) _
  rw [ambientSubalgebraExpectation_vector, ContinuousLinearMap.mul_apply,
    ambientSubalgebraExpectation_vector]
  have h := DFunLike.congr_fun (traceSubalgebraProjection_left_commutes φ S hb)
    (traceHilbertInclusion (faithfulTraceOfState φ) a)
  simpa only [ContinuousLinearMap.mul_apply, traceHilbertLeft_inclusion] using h.symm

theorem ambientSubalgebraExpectation_on_core (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] (a b : A) :
    (ambientSubalgebraExpectation φ S a).val (traceHilbertInclusion (faithfulTraceOfState φ) b) =
      traceHilbertRight φ b
        (traceSubalgebraProjection φ S (traceHilbertInclusion (faithfulTraceOfState φ) a)) := by
  have h := representedBicommutant_le_ambient (traceHilbertRepresentation φ) S
    (ambientSubalgebraExpectation φ S a).property
  change (ambientSubalgebraExpectation φ S a).val ∈
    (operatorBicommutant (traceHilbertRepresentation φ).range : Set _) at h
  rw [operatorBicommutant_coe] at h
  have he := DFunLike.congr_fun
    (h (traceHilbertRight φ b) (traceHilbertRight_mem_centralizer φ b))
    (traceHilbertInclusion (faithfulTraceOfState φ) 1)
  simpa only [ContinuousLinearMap.mul_apply, traceHilbertRight_inclusion, one_mul,
    ambientSubalgebraExpectation_vector] using he.symm

theorem ambientSubalgebraExpectation_mul_right (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] {b : A} (hb : b ∈ S) (a : A) :
    ambientSubalgebraExpectation φ S (a * b) = ambientSubalgebraExpectation φ S a *
      ⟨traceHilbertRepresentation φ b,
        represented_mem_subalgebra_bicommutant (traceHilbertRepresentation φ) S hb⟩ := by
  apply representedSubalgebra_vector_injective φ S
  change (ambientSubalgebraExpectation φ S (a * b)).val _ =
    ((ambientSubalgebraExpectation φ S a).val * traceHilbertRepresentation φ b) _
  rw [ambientSubalgebraExpectation_vector, ContinuousLinearMap.mul_apply,
    traceHilbertRepresentation_inclusion, mul_one, ambientSubalgebraExpectation_on_core]
  have h := DFunLike.congr_fun (traceSubalgebraProjection_right_commutes φ S hb)
    (traceHilbertInclusion (faithfulTraceOfState φ) a)
  simpa only [ContinuousLinearMap.mul_apply, traceHilbertRight_inclusion] using h.symm

end CStarAbsorption
