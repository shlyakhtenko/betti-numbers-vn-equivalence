import CStarAbsorption.TraceSubalgebraCompression
import CStarAbsorption.TraceRightCommutantState

/-! The subalgebra trace completion is its actual closed ambient L2 subspace. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

noncomputable def traceSubalgebraInclusion (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) : S →ₗ[ℂ] traceSubalgebraSpace φ S :=
  (coreTraceInclusion (faithfulTraceOfState φ) S).codRestrict
    (traceSubalgebraSpace φ S) (fun a => traceSubalgebraSpace_inclusion_mem φ S a.property)

theorem traceSubalgebraInclusion_dense (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) : DenseRange (traceSubalgebraInclusion φ S) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  exact Set.Subset.rfl

theorem traceSubalgebraInclusion_inner (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a b : S) :
    inner ℂ (traceSubalgebraInclusion φ S a) (traceSubalgebraInclusion φ S b) =
      (restrictFaithfulTrace (faithfulTraceOfState φ) S).functional (star a * b) :=
  coreTraceInclusion_inner (faithfulTraceOfState φ) S a b

noncomputable def traceSubalgebraGNSEquiv (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) :
    TraceHilbert (restrictFaithfulTrace (faithfulTraceOfState φ) S) ≃ₗᵢ[ℂ]
      traceSubalgebraSpace φ S :=
  traceRealizationComparison (restrictFaithfulTrace (faithfulTraceOfState φ) S)
    (traceSubalgebraInclusion φ S) (traceSubalgebraInclusion_dense φ S)
    (traceSubalgebraInclusion_inner φ S)

theorem traceSubalgebraGNSEquiv_inclusion (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : S) :
    traceSubalgebraGNSEquiv φ S
      (traceHilbertInclusion (restrictFaithfulTrace (faithfulTraceOfState φ) S) a) =
        traceSubalgebraInclusion φ S a :=
  traceRealizationComparison_apply (restrictFaithfulTrace (faithfulTraceOfState φ) S)
    (traceSubalgebraInclusion φ S) (traceSubalgebraInclusion_dense φ S)
    (traceSubalgebraInclusion_inner φ S) a

theorem closedSubalgebraStarOrderedRing (S : StarSubalgebra ℂ A)
    [IsClosed (S : Set A)] : StarOrderedRing S := by
  apply StarOrderedRing.of_nonneg_iff'
  · intro x y h z
    change z.val + x.val ≤ z.val + y.val
    simpa only [add_comm] using add_le_add_left (show x.val ≤ y.val from h) z.val
  · intro a
    constructor
    · intro ha
      have hm : CFC.sqrt a.val ∈ S := by
        rw [CFC.sqrt_eq_real_sqrt a.val ha]
        exact cfcₙ_mem (𝕜' := ℂ) Real.sqrt (s := S) a.property
      refine ⟨⟨CFC.sqrt a.val, hm⟩, ?_⟩
      apply Subtype.ext
      change a.val = star (CFC.sqrt a.val) * CFC.sqrt a.val
      rw [(CFC.sqrt_nonneg a.val).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self a.val ha]
    · rintro ⟨b, rfl⟩
      exact star_mul_self_nonneg b.val

noncomputable def subalgebraPositiveMap (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) : S →ₚ[ℂ] ℂ where
  toFun a := φ.positiveMap a.val
  map_add' a b := map_add φ.positiveMap a.val b.val
  map_smul' c a := map_smul φ.positiveMap c a.val
  monotone' := fun _ _ hab => φ.positiveMap.monotone hab

noncomputable def subalgebraTracialState (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] :
    letI := closedSubalgebraStarOrderedRing S
    FaithfulTracialState S := by
  letI := closedSubalgebraStarOrderedRing S
  exact { positiveMap := subalgebraPositiveMap φ S
          normalized := φ.normalized
          faithful := fun a ha => Subtype.ext (φ.faithful a.val ha)
          tracial := fun a b => φ.tracial a.val b.val }

theorem subalgebraTracialState_trace (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] :
    letI := closedSubalgebraStarOrderedRing S
    faithfulTraceOfState (subalgebraTracialState φ S) =
      restrictFaithfulTrace (faithfulTraceOfState φ) S := rfl

noncomputable def traceSubalgebraTransportedCompression (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A) :
    TraceHilbert (restrictFaithfulTrace (faithfulTraceOfState φ) S) →L[ℂ]
      TraceHilbert (restrictFaithfulTrace (faithfulTraceOfState φ) S) :=
  (traceSubalgebraGNSEquiv φ S).symm.conjStarAlgEquiv
    (traceSubalgebraCompressedOperator φ S a)

theorem traceSubalgebraTransportedCompression_norm_le (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A) :
    ‖traceSubalgebraTransportedCompression φ S a‖ ≤ ‖a‖ := by
  exact (StarAlgEquiv.norm_map (traceSubalgebraGNSEquiv φ S).symm.conjStarAlgEquiv
    (traceSubalgebraCompressedOperator φ S a)).le.trans
      (traceSubalgebraCompressedOperator_norm_le φ S a)

theorem traceSubalgebraGNSEquiv_right (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] (a : S) :
    letI := closedSubalgebraStarOrderedRing S
    ∀ ξ : TraceHilbert (faithfulTraceOfState (subalgebraTracialState φ S)),
    (traceSubalgebraGNSEquiv φ S (traceHilbertRight (subalgebraTracialState φ S) a ξ) :
      TraceHilbert (faithfulTraceOfState φ)) =
        traceHilbertRight φ a.val (traceSubalgebraGNSEquiv φ S ξ) := by
  letI := closedSubalgebraStarOrderedRing S
  intro ξ
  refine (traceHilbertInclusion_dense (faithfulTraceOfState (subalgebraTracialState φ S))).induction_on ξ
    (isClosed_eq
      (continuous_subtype_val.comp ((traceSubalgebraGNSEquiv φ S).continuous.comp
        (traceHilbertRight (subalgebraTracialState φ S) a).continuous))
      ((traceHilbertRight φ a.val).continuous.comp
        (continuous_subtype_val.comp (traceSubalgebraGNSEquiv φ S).continuous))) ?_
  intro b
  rw [traceHilbertRight_inclusion]
  change (traceSubalgebraGNSEquiv φ S
    (traceHilbertInclusion (restrictFaithfulTrace (faithfulTraceOfState φ) S) (b * a)) :
      TraceHilbert (faithfulTraceOfState φ)) =
    traceHilbertRight φ a.val (traceSubalgebraGNSEquiv φ S
      (traceHilbertInclusion (restrictFaithfulTrace (faithfulTraceOfState φ) S) b))
  rw [traceSubalgebraGNSEquiv_inclusion, traceSubalgebraGNSEquiv_inclusion]
  exact (traceHilbertRight_inclusion φ a.val b.val).symm

theorem traceSubalgebraTransportedCompression_apply (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A)
    (ξ : TraceHilbert (restrictFaithfulTrace (faithfulTraceOfState φ) S)) :
    (traceSubalgebraGNSEquiv φ S (traceSubalgebraTransportedCompression φ S a ξ) :
      TraceHilbert (faithfulTraceOfState φ)) =
        traceSubalgebraCompression φ S a (traceSubalgebraGNSEquiv φ S ξ) := by
  simp only [traceSubalgebraTransportedCompression,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

set_option maxHeartbeats 800000 in
theorem traceSubalgebraTransportedCompression_mem (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] (a : A) :
    letI := closedSubalgebraStarOrderedRing S
    traceSubalgebraTransportedCompression φ S a ∈
      operatorBicommutant (traceHilbertRepresentation (subalgebraTracialState φ S)).range := by
  letI := closedSubalgebraStarOrderedRing S
  apply traceRightCommutant_le_bicommutant (subalgebraTracialState φ S)
  apply (traceRightCommutant_mem (subalgebraTracialState φ S) _).mpr
  intro b
  ext ξ
  apply (traceSubalgebraGNSEquiv φ S).injective
  apply Subtype.val_injective
  calc
    _ = traceHilbertRight φ b.val
        (traceSubalgebraGNSEquiv φ S (traceSubalgebraTransportedCompression φ S a ξ)) :=
      traceSubalgebraGNSEquiv_right φ S b _
    _ = traceHilbertRight φ b.val
        (traceSubalgebraCompression φ S a (traceSubalgebraGNSEquiv φ S ξ)) :=
      congrArg (traceHilbertRight φ b.val) (traceSubalgebraTransportedCompression_apply φ S a ξ)
    _ = traceSubalgebraCompression φ S a
        (traceHilbertRight φ b.val (traceSubalgebraGNSEquiv φ S ξ)) :=
      (DFunLike.congr_fun (traceSubalgebraCompression_right_commutes φ S a b.property)
        (traceSubalgebraGNSEquiv φ S ξ : TraceHilbert (faithfulTraceOfState φ))).symm
    _ = traceSubalgebraCompression φ S a
        (traceSubalgebraGNSEquiv φ S (traceHilbertRight (subalgebraTracialState φ S) b ξ)) :=
      congrArg (traceSubalgebraCompression φ S a) (traceSubalgebraGNSEquiv_right φ S b ξ).symm
    _ = _ := (traceSubalgebraTransportedCompression_apply φ S a
      (traceHilbertRight (subalgebraTracialState φ S) b ξ)).symm

noncomputable def traceSubalgebraExpectationOperator (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] (a : A) :
    letI := closedSubalgebraStarOrderedRing S
    (operatorBicommutant
      (traceHilbertRepresentation (subalgebraTracialState φ S)).range).toStarSubalgebra :=
  ⟨traceSubalgebraTransportedCompression φ S a, traceSubalgebraTransportedCompression_mem φ S a⟩

theorem traceSubalgebraExpectationOperator_norm_le (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] (a : A) :
    ‖traceSubalgebraExpectationOperator φ S a‖ ≤ ‖a‖ :=
  traceSubalgebraTransportedCompression_norm_le φ S a

theorem traceSubalgebraTransportedCompression_unit (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A) :
    (traceSubalgebraGNSEquiv φ S (traceSubalgebraTransportedCompression φ S a
      (traceHilbertInclusion (restrictFaithfulTrace (faithfulTraceOfState φ) S) 1)) :
        TraceHilbert (faithfulTraceOfState φ)) =
      traceSubalgebraProjection φ S (traceHilbertInclusion (faithfulTraceOfState φ) a) := by
  rw [traceSubalgebraTransportedCompression_apply, traceSubalgebraGNSEquiv_inclusion]
  exact traceSubalgebraCompression_unit_vector φ S a

end CStarAbsorption
