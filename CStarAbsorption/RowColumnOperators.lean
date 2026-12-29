import CStarAbsorption.CreationCompression
import CStarAbsorption.CoarseSandwich

/-! # Creation and annihilation tensor operators and row-column size -/
namespace CStarAbsorption

open scoped TensorProduct
open MulOpposite Complementation

variable (G : Type*) [Group G]

noncomputable def creationTensor : CoarseTensor (reducedGroupAlgebra G) →ₗ[ℂ]
    (ListHilbert G →L[ℂ] ListHilbert G) :=
  coarseSandwich (reducedInclusionAmbient G) (creation G)

noncomputable def annihilationTensor : CoarseTensor (reducedGroupAlgebra G) →ₗ[ℂ]
    (ListHilbert G →L[ℂ] ListHilbert G) :=
  coarseSandwich (reducedInclusionAmbient G) (star (creation G))

noncomputable def gaussianTensor : CoarseTensor (reducedGroupAlgebra G) →ₗ[ℂ]
    (ListHilbert G →L[ℂ] ListHilbert G) :=
  coarseSandwich (reducedInclusionAmbient G) (semicircularOperator G)

/-- The operator expression for row-column size; definiteness is a separate theorem. -/
noncomputable def rowColumnSize (U : CoarseTensor (reducedGroupAlgebra G)) : ℝ :=
  ‖creationTensor G U‖ + ‖annihilationTensor G U‖

theorem gaussianTensor_decomposition (U : CoarseTensor (reducedGroupAlgebra G)) :
    gaussianTensor G U = creationTensor G U + annihilationTensor G U :=
  coarseSandwich_add_target _ _ _ U

theorem gaussianTensor_norm_le (U : CoarseTensor (reducedGroupAlgebra G)) :
    ‖gaussianTensor G U‖ ≤ rowColumnSize G U := by
  rw [gaussianTensor_decomposition]
  exact norm_add_le _ _

theorem creationTensor_gram {I : Type*} (s : Finset I) (a b : I → reducedGroupAlgebra G) :
    star (creationTensor G (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i))) *
      creationTensor G (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i)) =
    reducedInclusionAmbient G
      (∑ i ∈ s, ∑ j ∈ s, canonicalTrace G (star (a i) * a j) • (star (b i) * b j)) := by
  have h := sandwich_creation_sum_gram s (reducedInclusionAmbient G) (creation G)
    (canonicalTrace G).toLinearMap (fun x => creation_reduced_compression x) a b
  simpa only [creationTensor, map_sum, coarseSandwich_tmul, map_smul, map_mul,
    mul_smul_comm, smul_mul_assoc, mul_one] using h

theorem annihilationTensor_gram {I : Type*} (s : Finset I) (a b : I → reducedGroupAlgebra G) :
    annihilationTensor G (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i)) *
      star (annihilationTensor G (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i))) =
    reducedInclusionAmbient G
      (∑ i ∈ s, ∑ j ∈ s, canonicalTrace G (b i * star (b j)) • (a i * star (a j))) := by
  have h := sandwich_annihilation_sum_gram s (reducedInclusionAmbient G) (creation G)
    (canonicalTrace G).toLinearMap (fun x => creation_reduced_compression x) a b
  simpa only [annihilationTensor, map_sum, coarseSandwich_tmul, map_smul, map_mul,
    mul_smul_comm, smul_mul_assoc, mul_one] using h

theorem creationTensor_norm {I : Type*} (s : Finset I) (a b : I → reducedGroupAlgebra G) :
    ‖creationTensor G (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i))‖ =
      Real.sqrt ‖∑ i ∈ s, ∑ j ∈ s, canonicalTrace G (star (a i) * a j) • (star (b i) * b j)‖ := by
  have h := congrArg norm (creationTensor_gram G s a b)
  change ‖star (creationTensor G _) * creationTensor G _‖ = ‖reducedInclusionCLM G _‖ at h
  rw [CStarRing.norm_star_mul_self (x := creationTensor G (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i))),
    reducedInclusionCLM_norm] at h
  rw [← h, Real.sqrt_mul_self (norm_nonneg _)]

theorem annihilationTensor_norm {I : Type*} (s : Finset I) (a b : I → reducedGroupAlgebra G) :
    ‖annihilationTensor G (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i))‖ =
      Real.sqrt ‖∑ i ∈ s, ∑ j ∈ s, canonicalTrace G (b i * star (b j)) • (a i * star (a j))‖ := by
  have h := congrArg norm (annihilationTensor_gram G s a b)
  change ‖annihilationTensor G _ * star (annihilationTensor G _)‖ = ‖reducedInclusionCLM G _‖ at h
  rw [CStarRing.norm_self_mul_star (x := annihilationTensor G (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i))),
    reducedInclusionCLM_norm] at h
  rw [← h, Real.sqrt_mul_self (norm_nonneg _)]

theorem rowColumnSize_sum {I : Type*} (s : Finset I) (a b : I → reducedGroupAlgebra G) :
    rowColumnSize G (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i)) =
      Real.sqrt ‖∑ i ∈ s, ∑ j ∈ s, canonicalTrace G (star (a i) * a j) • (star (b i) * b j)‖ +
      Real.sqrt ‖∑ i ∈ s, ∑ j ∈ s, canonicalTrace G (b i * star (b j)) • (a i * star (a j))‖ := by
  rw [rowColumnSize, creationTensor_norm, annihilationTensor_norm]

theorem rowColumnSize_nonneg (U : CoarseTensor (reducedGroupAlgebra G)) :
    0 ≤ rowColumnSize G U := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem rowColumnSize_zero : rowColumnSize G 0 = 0 := by
  rw [rowColumnSize, (creationTensor G).map_zero, (annihilationTensor G).map_zero,
    norm_zero, zero_add]

theorem rowColumnSize_smul (c : ℂ) (U : CoarseTensor (reducedGroupAlgebra G)) :
    rowColumnSize G (c • U) = ‖c‖ * rowColumnSize G U := by
  simp only [rowColumnSize, map_smul, norm_smul, mul_add]

theorem rowColumnSize_add_le (U V : CoarseTensor (reducedGroupAlgebra G)) :
    rowColumnSize G (U + V) ≤ rowColumnSize G U + rowColumnSize G V := by
  calc
    _ ≤ (‖creationTensor G U‖ + ‖creationTensor G V‖) +
        (‖annihilationTensor G U‖ + ‖annihilationTensor G V‖) := by
      simpa only [rowColumnSize, map_add] using
        add_le_add (norm_add_le (creationTensor G U) (creationTensor G V))
          (norm_add_le (annihilationTensor G U) (annihilationTensor G V))
    _ = _ := by simp only [rowColumnSize]; abel

end CStarAbsorption
