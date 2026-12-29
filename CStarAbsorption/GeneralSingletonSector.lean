import CStarAbsorption.GeneralGaussianOperators

/-! Lower Gaussian bound in the general pointed list model. -/
namespace CStarAbsorption
open Complementation
variable {G : Type*} [One G]

omit [One G] in
theorem tailEmbedding_head_norm (t : List G) (x : GroupHilbert G →L[ℂ] GroupHilbert G) :
    ‖(headAmplificationHom G x).comp (tailEmbedding G t).toContinuousLinearMap‖ = ‖x‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro ξ
    change ‖headAmplification x (tailEmbedding G t ξ)‖ ≤ ‖x‖ * ‖ξ‖
    rw [headAmplification_tailEmbedding, (tailEmbedding G t).norm_map]
    exact x.le_opNorm ξ
  · change ‖x‖ ≤ _
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro ξ
    have h := ((headAmplificationHom G x).comp
      (tailEmbedding G t).toContinuousLinearMap).le_opNorm ξ
    change ‖headAmplification x (tailEmbedding G t ξ)‖ ≤
      ‖(headAmplificationHom G x).comp (tailEmbedding G t).toContinuousLinearMap‖ * ‖ξ‖ at h
    simpa only [headAmplification_tailEmbedding, (tailEmbedding G t).norm_map] using h

theorem generalAnnihilationTensor_singleton_sector
    (U : CoarseTensor (GroupHilbert G →L[ℂ] GroupHilbert G)) (ξ : GroupHilbert G) :
    generalAnnihilationTensor G U (tailEmbedding G [] ξ) = 0 := by
  induction U using TensorProduct.induction_on with
  | zero => rw [(generalAnnihilationTensor G).map_zero, ContinuousLinearMap.zero_apply]
  | tmul a b =>
    change (headAmplification a * star (creation G) *
      headAmplification (MulOpposite.unop b)) (tailEmbedding G [] ξ) = 0
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      headAmplification_tailEmbedding, general_annihilation_singleton_sector, map_zero]
  | add U V hU hV =>
    rw [map_add, ContinuousLinearMap.add_apply, hU, hV, add_zero]

theorem generalGaussianTensor_singleton_sector
    (U : CoarseTensor (GroupHilbert G →L[ℂ] GroupHilbert G)) (ξ : GroupHilbert G) :
    generalGaussianTensor G U (tailEmbedding G [] ξ) =
      generalCreationTensor G U (tailEmbedding G [] ξ) := by
  rw [generalGaussianTensor_decomposition, ContinuousLinearMap.add_apply,
    generalAnnihilationTensor_singleton_sector, add_zero]

omit [One G] in
/-- A head-amplified Gram operator is detected on each fixed-tail sector. -/
theorem norm_le_of_gram_headAmplification (T : ListHilbert G →L[ℂ] ListHilbert G)
    (q : GroupHilbert G →L[ℂ] GroupHilbert G) (hq : star T * T = headAmplificationHom G q)
    (t : List G) :
    ‖T‖ ≤ ‖T.comp (tailEmbedding G t).toContinuousLinearMap‖ := by
  have hn : ‖q‖ = ‖T‖ * ‖T‖ := by
    exact (headAmplification_norm q).symm.trans
      ((congrArg norm hq).symm.trans (CStarRing.norm_star_mul_self (x := T)))
  have hb := (star T).opNorm_comp_le (T.comp (tailEmbedding G t).toContinuousLinearMap)
  have he : (star T).comp (T.comp (tailEmbedding G t).toContinuousLinearMap) =
      (headAmplificationHom G q).comp (tailEmbedding G t).toContinuousLinearMap := by
    rw [← hq]
    rfl
  rw [he, tailEmbedding_head_norm, norm_star T, hn] at hb
  by_cases hz : ‖T‖ = 0
  · rw [hz]
    exact norm_nonneg _
  · exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg T) (Ne.symm hz))).mp hb

open scoped TensorProduct
open MulOpposite

theorem generalCreationTensor_norm_le_gaussian_sum {I : Type*} (s : Finset I)
    (a b : I → (GroupHilbert G →L[ℂ] GroupHilbert G)) :
    ‖generalCreationTensor G (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i))‖ ≤
      ‖generalGaussianTensor G (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i))‖ := by
  let U := ∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i)
  have h := norm_le_of_gram_headAmplification (generalCreationTensor G U) _
    (generalCreationTensor_gram G s a b) []
  have he : (generalCreationTensor G U).comp (tailEmbedding G []).toContinuousLinearMap =
      (generalGaussianTensor G U).comp (tailEmbedding G []).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro ξ
    exact (generalGaussianTensor_singleton_sector U ξ).symm
  rw [he] at h
  refine h.trans ?_
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro ξ
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    (tailEmbedding G []).norm_map] using
      (generalGaussianTensor G U).le_opNorm (tailEmbedding G [] ξ)

theorem generalCreationTensor_norm_le_gaussian (U : CoarseTensor (GroupHilbert G →L[ℂ] GroupHilbert G)) :
    ‖generalCreationTensor G U‖ ≤ ‖generalGaussianTensor G U‖ := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset U
  simpa only [op_unop] using generalCreationTensor_norm_le_gaussian_sum s
    (fun i => i.1) (fun i => unop i.2)

theorem generalCreationTensor_dagger (U : CoarseTensor (GroupHilbert G →L[ℂ] GroupHilbert G)) :
    generalCreationTensor G (coarseDagger _ U) = star (generalAnnihilationTensor G U) := by
  have h := coarseSandwich_dagger (headAmplificationHom G) (star (creation G)) U
  simpa only [star_star, generalCreationTensor, generalAnnihilationTensor] using h

theorem generalGaussianTensor_dagger (U : CoarseTensor (GroupHilbert G →L[ℂ] GroupHilbert G)) :
    generalGaussianTensor G (coarseDagger _ U) = star (generalGaussianTensor G U) := by
  have h := coarseSandwich_dagger (headAmplificationHom G) (semicircularOperator G) U
  simpa only [semicircularOperator, star_add, star_star, add_comm, generalGaussianTensor] using h

theorem generalAnnihilationTensor_norm_le_gaussian (U : CoarseTensor (GroupHilbert G →L[ℂ] GroupHilbert G)) :
    ‖generalAnnihilationTensor G U‖ ≤ ‖generalGaussianTensor G U‖ := by
  have h := generalCreationTensor_norm_le_gaussian (coarseDagger _ U)
  rw [generalCreationTensor_dagger, generalGaussianTensor_dagger,
    norm_star (generalAnnihilationTensor G U), norm_star (generalGaussianTensor G U)] at h
  exact h

theorem generalGaussianTensor_lower_bound (U : CoarseTensor (GroupHilbert G →L[ℂ] GroupHilbert G)) :
    (1 / 2 : ℝ) * intrinsicRowColumnSize (pointedHeadState G) U ≤ ‖generalGaussianTensor G U‖ := by
  have hL := generalCreationTensor_norm_le_gaussian U
  have hR := generalAnnihilationTensor_norm_le_gaussian U
  rw [intrinsicRowColumnSize_head_operators]
  linarith

end CStarAbsorption
