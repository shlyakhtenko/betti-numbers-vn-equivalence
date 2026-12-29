import CStarAbsorption.TraceRightMultiplication

/-! Contractivity of selfadjoint projection in the tracial L2 norm. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem tracePreHilbert_selfAdjointPart_norm_le (φ : FaithfulTracialState B) (x : B) :
    ‖tracePreHilbertEquiv (faithfulTraceOfState φ) (selfAdjointPart ℝ x : B)‖ ≤
      ‖tracePreHilbertEquiv (faithfulTraceOfState φ) x‖ := by
  let e := (tracePreHilbertEquiv (faithfulTraceOfState φ)).restrictScalars ℝ
  change ‖e (selfAdjointPart ℝ x : B)‖ ≤ ‖e x‖
  rw [selfAdjointPart_apply_coe, map_smul, map_add, norm_smul]
  have h := norm_add_le (e x) (e (star x))
  have hs : ‖e (star x)‖ = ‖e x‖ := tracePreHilbert_star_norm φ x
  rw [hs] at h
  norm_num
  linarith

theorem tracePreHilbert_selfAdjointPart_sub_norm_le (φ : FaithfulTracialState B)
    (x y : B) (hy : IsSelfAdjoint y) :
    ‖tracePreHilbertEquiv (faithfulTraceOfState φ) ((selfAdjointPart ℝ x : B) - y)‖ ≤
      ‖tracePreHilbertEquiv (faithfulTraceOfState φ) (x - y)‖ := by
  have h := tracePreHilbert_selfAdjointPart_norm_le φ (x - y)
  simpa only [map_sub, AddSubgroup.coe_sub, hy.coe_selfAdjointPart_apply ℝ] using h

omit [PartialOrder B] [StarOrderedRing B] in
theorem starAlgHom_selfAdjointPart {A : Type*} [CStarAlgebra A]
    (f : A →⋆ₐ[ℂ] B) (x : A) :
    f (selfAdjointPart ℝ x : A) = (selfAdjointPart ℝ (f x) : B) := by
  change (f.restrictScalars ℝ) _ = _
  simp only [selfAdjointPart_apply_coe, map_smul, map_add, map_star,
    StarAlgHom.restrictScalars_apply]

omit [PartialOrder B] [StarOrderedRing B] in
theorem selfAdjointPart_norm_le (x : B) : ‖(selfAdjointPart ℝ x : B)‖ ≤ ‖x‖ := by
  rw [selfAdjointPart_apply_coe, norm_smul]
  have h := norm_add_le x (star x)
  rw [norm_star] at h
  norm_num
  linarith

omit [PartialOrder B] [StarOrderedRing B] in
theorem selfAdjointPart_complex_decomposition (x : B) :
    (selfAdjointPart ℝ x : B) + Complex.I •
      (selfAdjointPart ℝ (-Complex.I • x) : B) = x := by
  simp only [selfAdjointPart_apply_coe, star_smul, star_neg, Complex.star_def,
    Complex.conj_I]
  simp only [invOf_eq_inv]
  match_scalars <;> ring_nf <;> norm_num

end CStarAbsorption
