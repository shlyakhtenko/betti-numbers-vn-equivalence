import CStarAbsorption.TraceSubalgebraAmbient

/-! Restriction of a star algebra of operators to a common invariant closed subspace. -/
namespace CStarAbsorption
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def invariantSubspaceOperator (K : Submodule ℂ H)
    (T : H →L[ℂ] H) (hT : Set.MapsTo T K K) : K →L[ℂ] K :=
  (T.comp K.subtypeL).codRestrict K (fun x => hT x.property)

noncomputable def invariantSubspaceHom (N : StarSubalgebra ℂ (H →L[ℂ] H))
    (K : Submodule ℂ H) [CompleteSpace K]
    (h : ∀ T : N, Set.MapsTo T.val K K) : N →⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun T := invariantSubspaceOperator K T.val (h T)
  map_zero' := ContinuousLinearMap.ext (fun x => Subtype.ext rfl)
  map_one' := ContinuousLinearMap.ext (fun x => Subtype.ext rfl)
  map_add' T U := ContinuousLinearMap.ext (fun x => Subtype.ext rfl)
  map_mul' T U := ContinuousLinearMap.ext (fun x => Subtype.ext rfl)
  commutes' c := ContinuousLinearMap.ext (fun x => Subtype.ext rfl)
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    exact ContinuousLinearMap.adjoint_inner_left T.val y.val x.val


theorem starAlgHom_nonneg_of_injective {B C : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (f : B →⋆ₐ[ℂ] C) (hf : Function.Injective f) {b : B} (hb : 0 ≤ f b) : 0 ≤ b := by
  have hs : IsSelfAdjoint b := by
    change star b = b
    apply hf
    simpa only [map_star] using hb.isSelfAdjoint.star_eq
  apply (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) b hs).mpr
  rw [← hs.map_spectrum_real f hf]
  exact spectrum_nonneg_of_nonneg hb

section Tracial
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem representedSubalgebra_invariant (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A)
    (T : (operatorBicommutant (S.map (traceHilbertRepresentation φ))).toStarSubalgebra) :
    Set.MapsTo T.val (traceSubalgebraSpace φ S) (traceSubalgebraSpace φ S) := by
  have hp : traceSubalgebraProjection φ S ∈
      Set.centralizer (S.map (traceHilbertRepresentation φ) : Set _) := by
    rintro b ⟨a, ha, rfl⟩
    exact traceSubalgebraProjection_left_commutes φ S ha
  have ht := T.property
  change T.val ∈ (operatorBicommutant (S.map (traceHilbertRepresentation φ)) : Set _) at ht
  rw [operatorBicommutant_coe] at ht
  intro ξ hξ
  apply (traceSubalgebraSpace φ S).starProjection_eq_self_iff.mp
  exact (DFunLike.congr_fun (ht (traceSubalgebraProjection φ S) hp) ξ).trans
    (congrArg T.val ((traceSubalgebraSpace φ S).starProjection_eq_self_iff.mpr hξ))

noncomputable def representedSubalgebraRestriction (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) :
    (operatorBicommutant (S.map (traceHilbertRepresentation φ))).toStarSubalgebra →⋆ₐ[ℂ]
      (traceSubalgebraSpace φ S →L[ℂ] traceSubalgebraSpace φ S) :=
  invariantSubspaceHom _ _ (representedSubalgebra_invariant φ S)

theorem representedSubalgebraRestriction_injective (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) : Function.Injective (representedSubalgebraRestriction φ S) := by
  intro T U h
  apply representedSubalgebra_vector_injective φ S
  have he := DFunLike.congr_fun h
    ⟨traceHilbertInclusion (faithfulTraceOfState φ) 1,
      traceSubalgebraSpace_inclusion_mem φ S S.one_mem⟩
  exact congrArg (fun ξ : traceSubalgebraSpace φ S =>
    (ξ : TraceHilbert (faithfulTraceOfState φ))) he

theorem representedSubalgebraRestriction_norm (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A)
    (T : (operatorBicommutant (S.map (traceHilbertRepresentation φ))).toStarSubalgebra) :
    ‖representedSubalgebraRestriction φ S T‖ = ‖T‖ := by
  letI := vonNeumann_norm_isClosed (operatorBicommutant (S.map (traceHilbertRepresentation φ)))
  exact NonUnitalStarAlgHom.norm_map (representedSubalgebraRestriction φ S)
    (representedSubalgebraRestriction_injective φ S) T

theorem representedSubalgebraRestriction_expectation (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] (a : A) :
    representedSubalgebraRestriction φ S (ambientSubalgebraExpectation φ S a) =
      traceSubalgebraCompressedOperator φ S a := by
  apply DFunLike.coe_injective
  apply (traceSubalgebraInclusion_dense φ S).equalizer
    (representedSubalgebraRestriction φ S (ambientSubalgebraExpectation φ S a)).continuous
    (traceSubalgebraCompressedOperator φ S a).continuous
  funext b
  apply Subtype.ext
  change (ambientSubalgebraExpectation φ S a).val
      (traceHilbertInclusion (faithfulTraceOfState φ) b.val) =
    traceSubalgebraCompression φ S a (traceHilbertInclusion (faithfulTraceOfState φ) b.val)
  rw [ambientSubalgebraExpectation_on_core, traceSubalgebraCompression_inclusion φ S a b.property]

theorem ambientSubalgebraExpectation_norm_le (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] (a : A) :
    ‖ambientSubalgebraExpectation φ S a‖ ≤ ‖a‖ := by
  rw [← representedSubalgebraRestriction_norm φ S,
    representedSubalgebraRestriction_expectation]
  exact traceSubalgebraCompressedOperator_norm_le φ S a

theorem traceSubalgebraCompressedOperator_nonneg (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) {a : A} (ha : 0 ≤ a) :
    0 ≤ traceSubalgebraCompressedOperator φ S a := by
  have hL : 0 ≤ traceHilbertRepresentation φ a := map_nonneg (traceHilbertRepresentation φ) ha
  have hP := IsSelfAdjoint.conjugate_nonneg hL (isSelfAdjoint_starProjection (traceSubalgebraSpace φ S))
  have hC : (traceSubalgebraCompression φ S a).IsPositive :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).mp hP
  apply (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
  exact ⟨fun x y => hC.isSymmetric x.val y.val, fun x => hC.re_inner_nonneg_left x.val⟩

set_option maxHeartbeats 800000 in
theorem ambientSubalgebraExpectation_nonneg (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] {a : A} (ha : 0 ≤ a) :
    0 ≤ ambientSubalgebraExpectation φ S a := by
  let N := operatorBicommutant (S.map (traceHilbertRepresentation φ))
  letI := vonNeumann_norm_isClosed N
  letI := vonNeumannStarOrderedRing N
  apply starAlgHom_nonneg_of_injective (B := N.toStarSubalgebra)
    (C := traceSubalgebraSpace φ S →L[ℂ] traceSubalgebraSpace φ S)
    (representedSubalgebraRestriction φ S) (representedSubalgebraRestriction_injective φ S)
  exact (representedSubalgebraRestriction_expectation φ S a).symm ▸
    traceSubalgebraCompressedOperator_nonneg φ S ha

noncomputable def ambientSubalgebraExpectationPositive (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] :
    A →ₚ[ℂ] (operatorBicommutant (S.map (traceHilbertRepresentation φ))).toStarSubalgebra where
  toLinearMap := ambientSubalgebraExpectationLinear φ S
  monotone' := by
    letI := vonNeumannStarOrderedRing (operatorBicommutant (S.map (traceHilbertRepresentation φ)))
    intro a b hab
    have h := ambientSubalgebraExpectation_nonneg φ S (sub_nonneg.mpr hab)
    change 0 ≤ ambientSubalgebraExpectationLinear φ S (b - a) at h
    rw [map_sub, sub_nonneg] at h
    exact h

theorem ambientSubalgebraExpectation_one (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] :
    ambientSubalgebraExpectation φ S 1 = 1 := by
  apply Subtype.ext
  change (ambientSubalgebraExpectation φ S 1).val = 1
  rw [ambientSubalgebraExpectation_fixes φ S S.one_mem, map_one]

theorem ambientSubalgebraExpectation_star (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] (a : A) :
    ambientSubalgebraExpectation φ S (star a) = star (ambientSubalgebraExpectation φ S a) := by
  let N := operatorBicommutant (S.map (traceHilbertRepresentation φ))
  letI := vonNeumann_norm_isClosed N
  letI := vonNeumannStarOrderedRing N
  exact map_star (ambientSubalgebraExpectationPositive φ S) a

end Tracial

end CStarAbsorption
