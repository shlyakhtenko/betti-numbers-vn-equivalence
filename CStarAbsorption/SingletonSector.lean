import CStarAbsorption.RowColumnOperators
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # The singleton sector of the list representation -/
namespace CStarAbsorption
open Complementation
variable {G : Type*} [Group G]

theorem tailEmbedding_reduced_apply (t : List G) (x : reducedGroupAlgebra G)
    (ξ : GroupHilbert G) :
    reducedInclusionCLM G x (tailEmbedding G t ξ) = tailEmbedding G t (x.val ξ) := by
  classical
  refine (regularPolynomialInto_dense G).induction_on x ?_ ?_
  · apply isClosed_eq
    · exact (ContinuousLinearMap.apply ℂ (ListHilbert G) (tailEmbedding G t ξ)).continuous.comp (reducedInclusionCLM G).continuous
    · exact (tailEmbedding G t).continuous.comp
        ((ContinuousLinearMap.apply ℂ (GroupHilbert G) ξ).continuous.comp continuous_subtype_val)
  · intro p
    rw [regularPolynomialInto_sum]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
      reducedInclusionCLM_regular]
    apply Finset.sum_congr rfl
    intro g hg
    exact congrArg (fun z => p g • z)
      (DFunLike.congr_fun (tailEmbedding_intertwines t g) ξ)

theorem tailEmbedding_reduced_norm (t : List G) (x : reducedGroupAlgebra G) :
    ‖(reducedInclusionCLM G x).comp (tailEmbedding G t).toContinuousLinearMap‖ = ‖x‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro ξ
    change ‖reducedInclusionCLM G x (tailEmbedding G t ξ)‖ ≤ ‖x‖ * ‖ξ‖
    rw [tailEmbedding_reduced_apply, (tailEmbedding G t).norm_map]
    exact x.val.le_opNorm ξ
  · change ‖x.val‖ ≤ _
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro ξ
    have h := ((reducedInclusionCLM G x).comp
      (tailEmbedding G t).toContinuousLinearMap).le_opNorm ξ
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      tailEmbedding_reduced_apply, (tailEmbedding G t).norm_map] using h

theorem annihilation_singleton_sector (ξ : GroupHilbert G) :
    star (creation G) (tailEmbedding G [] ξ) = 0 := by
  have h : (star (creation G)).comp (tailEmbedding G []).toContinuousLinearMap = 0 := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (groupDelta_dense_span G))
    rintro _ ⟨g, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      tailEmbedding_delta, annihilation_singleton, ContinuousLinearMap.zero_apply]
  exact DFunLike.congr_fun h ξ

theorem annihilationTensor_singleton_sector
    (U : CoarseTensor (reducedGroupAlgebra G)) (ξ : GroupHilbert G) :
    annihilationTensor G U (tailEmbedding G [] ξ) = 0 := by
  induction U using TensorProduct.induction_on with
  | zero => rw [(annihilationTensor G).map_zero, ContinuousLinearMap.zero_apply]
  | tmul a b =>
    change (reducedInclusionCLM G a * star (creation G) *
      reducedInclusionCLM G (MulOpposite.unop b)) (tailEmbedding G [] ξ) = 0
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      tailEmbedding_reduced_apply, annihilation_singleton_sector, map_zero]
  | add U V hU hV =>
    rw [map_add, ContinuousLinearMap.add_apply, hU, hV, add_zero]

theorem gaussianTensor_singleton_sector
    (U : CoarseTensor (reducedGroupAlgebra G)) (ξ : GroupHilbert G) :
    gaussianTensor G U (tailEmbedding G [] ξ) =
      creationTensor G U (tailEmbedding G [] ξ) := by
  rw [gaussianTensor_decomposition, ContinuousLinearMap.add_apply,
    annihilationTensor_singleton_sector, add_zero]

/-- A Gram operator from the represented group algebra is detected on each tail. -/
theorem norm_le_of_gram_inclusion (T : ListHilbert G →L[ℂ] ListHilbert G)
    (q : reducedGroupAlgebra G) (hq : star T * T = reducedInclusionCLM G q)
    (t : List G) :
    ‖T‖ ≤ ‖T.comp (tailEmbedding G t).toContinuousLinearMap‖ := by
  have hn : ‖q‖ = ‖T‖ * ‖T‖ := by
    rw [← reducedInclusionCLM_norm q, ← hq, CStarRing.norm_star_mul_self (x := T)]
  have hb := (star T).opNorm_comp_le (T.comp (tailEmbedding G t).toContinuousLinearMap)
  have he : (star T).comp (T.comp (tailEmbedding G t).toContinuousLinearMap) =
      (reducedInclusionCLM G q).comp (tailEmbedding G t).toContinuousLinearMap := by
    rw [← hq]
    rfl
  rw [he, tailEmbedding_reduced_norm, norm_star T, hn] at hb
  by_cases hz : ‖T‖ = 0
  · rw [hz]
    exact norm_nonneg _
  · exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg T) (Ne.symm hz))).mp hb

open scoped TensorProduct
open MulOpposite

theorem creationTensor_norm_le_gaussian_sum {I : Type*} (s : Finset I)
    (a b : I → reducedGroupAlgebra G) :
    ‖creationTensor G (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i))‖ ≤
      ‖gaussianTensor G (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i))‖ := by
  let U := ∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i)
  have h := norm_le_of_gram_inclusion (creationTensor G U) _
    (creationTensor_gram G s a b) []
  have he : (creationTensor G U).comp (tailEmbedding G []).toContinuousLinearMap =
      (gaussianTensor G U).comp (tailEmbedding G []).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro ξ
    exact (gaussianTensor_singleton_sector U ξ).symm
  rw [he] at h
  refine h.trans ?_
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro ξ
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    (tailEmbedding G []).norm_map] using
      (gaussianTensor G U).le_opNorm (tailEmbedding G [] ξ)

theorem creationTensor_norm_le_gaussian (U : CoarseTensor (reducedGroupAlgebra G)) :
    ‖creationTensor G U‖ ≤ ‖gaussianTensor G U‖ := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset U
  simpa only [op_unop] using creationTensor_norm_le_gaussian_sum s
    (fun i => i.1) (fun i => unop i.2)

theorem creationTensor_dagger (U : CoarseTensor (reducedGroupAlgebra G)) :
    creationTensor G (coarseDagger _ U) = star (annihilationTensor G U) := by
  have h := coarseSandwich_dagger (reducedInclusionAmbient G) (star (creation G)) U
  simpa only [star_star, creationTensor, annihilationTensor] using h

theorem gaussianTensor_dagger (U : CoarseTensor (reducedGroupAlgebra G)) :
    gaussianTensor G (coarseDagger _ U) = star (gaussianTensor G U) := by
  have h := coarseSandwich_dagger (reducedInclusionAmbient G) (semicircularOperator G) U
  simpa only [semicircularOperator, star_add, star_star, add_comm, gaussianTensor] using h

theorem annihilationTensor_norm_le_gaussian (U : CoarseTensor (reducedGroupAlgebra G)) :
    ‖annihilationTensor G U‖ ≤ ‖gaussianTensor G U‖ := by
  have h := creationTensor_norm_le_gaussian (coarseDagger _ U)
  rw [creationTensor_dagger, gaussianTensor_dagger,
    norm_star (annihilationTensor G U), norm_star (gaussianTensor G U)] at h
  exact h

theorem gaussianTensor_lower_bound (U : CoarseTensor (reducedGroupAlgebra G)) :
    (1 / 2 : ℝ) * rowColumnSize G U ≤ ‖gaussianTensor G U‖ := by
  have hL := creationTensor_norm_le_gaussian U
  have hR := annihilationTensor_norm_le_gaussian U
  unfold rowColumnSize
  linarith

end CStarAbsorption
