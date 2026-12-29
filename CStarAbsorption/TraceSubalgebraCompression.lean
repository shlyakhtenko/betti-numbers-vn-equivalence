import CStarAbsorption.TraceSubalgebraProjection

/-! Bounded compressed left multiplication for the subalgebra expectation construction. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

noncomputable def traceSubalgebraCompression (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A) :
    TraceHilbert (faithfulTraceOfState φ) →L[ℂ] TraceHilbert (faithfulTraceOfState φ) :=
  traceSubalgebraProjection φ S * traceHilbertLeft φ a * traceSubalgebraProjection φ S

theorem traceSubalgebraCompression_apply (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A) (ξ : TraceHilbert (faithfulTraceOfState φ)) :
    traceSubalgebraCompression φ S a ξ =
      traceSubalgebraProjection φ S (traceHilbertLeft φ a (traceSubalgebraProjection φ S ξ)) := rfl

theorem traceSubalgebraCompression_norm_le (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A) : ‖traceSubalgebraCompression φ S a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
  intro ξ
  calc
    _ ≤ ‖traceHilbertLeft φ a (traceSubalgebraProjection φ S ξ)‖ :=
      traceSubalgebraProjection_norm_le φ S _
    _ ≤ ‖traceHilbertLeft φ a‖ * ‖traceSubalgebraProjection φ S ξ‖ :=
      (traceHilbertLeft φ a).le_opNorm _
    _ ≤ ‖a‖ * ‖ξ‖ := by
      change ‖traceHilbertRepresentation φ a‖ * _ ≤ _
      rw [traceHilbertRepresentation_norm]
      exact mul_le_mul_of_nonneg_left (traceSubalgebraProjection_norm_le φ S ξ) (norm_nonneg a)

theorem traceSubalgebraCompression_mem (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A) (ξ : TraceHilbert (faithfulTraceOfState φ)) :
    traceSubalgebraCompression φ S a ξ ∈ traceSubalgebraSpace φ S :=
  (traceSubalgebraSpace φ S).starProjection_apply_mem _

theorem traceSubalgebraCompression_unit_vector (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A) :
    traceSubalgebraCompression φ S a (traceHilbertInclusion (faithfulTraceOfState φ) 1) =
      traceSubalgebraProjection φ S (traceHilbertInclusion (faithfulTraceOfState φ) a) := by
  rw [traceSubalgebraCompression_apply, traceSubalgebraProjection_fixes φ S S.one_mem,
    traceHilbertLeft_inclusion, mul_one]

theorem traceSubalgebraCompression_right_commutes (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A) {b : A} (hb : b ∈ S) :
    traceSubalgebraCompression φ S a * traceHilbertRight φ b =
      traceHilbertRight φ b * traceSubalgebraCompression φ S a := by
  have hP : Commute (traceSubalgebraProjection φ S) (traceHilbertRight φ b) :=
    (traceSubalgebraProjection_right_commutes φ S hb).symm
  have hL : Commute (traceHilbertLeft φ a) (traceHilbertRight φ b) :=
    traceHilbertLeft_right_commute φ a b
  exact ((hP.mul_left hL).mul_left hP).eq

theorem traceSubalgebraCompression_inclusion (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A) {b : A} (hb : b ∈ S) :
    traceSubalgebraCompression φ S a (traceHilbertInclusion (faithfulTraceOfState φ) b) =
      traceHilbertRight φ b
        (traceSubalgebraProjection φ S (traceHilbertInclusion (faithfulTraceOfState φ) a)) := by
  have h := DFunLike.congr_fun (traceSubalgebraCompression_right_commutes φ S a hb)
    (traceHilbertInclusion (faithfulTraceOfState φ) 1)
  simpa only [ContinuousLinearMap.mul_apply, traceHilbertRight_inclusion, one_mul,
    traceSubalgebraCompression_unit_vector] using h

theorem traceSubalgebraProjection_right_bound (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A) {b : A} (hb : b ∈ S) :
    ‖traceHilbertRight φ b
      (traceSubalgebraProjection φ S (traceHilbertInclusion (faithfulTraceOfState φ) a))‖ ≤
        ‖a‖ * ‖traceHilbertInclusion (faithfulTraceOfState φ) b‖ := by
  rw [← traceSubalgebraCompression_inclusion φ S a hb]
  exact ((traceSubalgebraCompression φ S a).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (traceSubalgebraCompression_norm_le φ S a) (norm_nonneg _))

noncomputable def traceSubalgebraCompressedOperator (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A) : traceSubalgebraSpace φ S →L[ℂ] traceSubalgebraSpace φ S :=
  ((traceSubalgebraCompression φ S a).comp (traceSubalgebraSpace φ S).subtypeL).codRestrict
    (traceSubalgebraSpace φ S) (fun ξ => traceSubalgebraCompression_mem φ S a ξ)

theorem traceSubalgebraCompressedOperator_norm_le (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A) : ‖traceSubalgebraCompressedOperator φ S a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
  intro ξ
  exact ((traceSubalgebraCompression φ S a).le_opNorm (ξ : TraceHilbert (faithfulTraceOfState φ))).trans
    (mul_le_mul_of_nonneg_right (traceSubalgebraCompression_norm_le φ S a) (norm_nonneg _))

theorem traceSubalgebraCompression_trace (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A) :
    inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      (traceSubalgebraCompression φ S a (traceHilbertInclusion (faithfulTraceOfState φ) 1)) =
        φ.positiveMap a := by
  rw [traceSubalgebraCompression_unit_vector, traceSubalgebraProjection_trace]

end CStarAbsorption
