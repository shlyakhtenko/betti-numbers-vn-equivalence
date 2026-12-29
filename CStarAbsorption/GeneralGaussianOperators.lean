import CStarAbsorption.GeneralCreationCompression
import CStarAbsorption.CoarseSandwich
import CStarAbsorption.IntrinsicRowColumn
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Gaussian tensor operators for arbitrary bounded head coefficients. -/
namespace CStarAbsorption
open Complementation MulOpposite
open scoped TensorProduct
variable (I : Type*) [One I]

noncomputable def pointedHeadState : (GroupHilbert I →L[ℂ] GroupHilbert I) →ₗ[ℂ] ℂ where
  toFun T := inner ℂ (groupDelta 1) (T (groupDelta 1))
  map_add' T R := by simp only [ContinuousLinearMap.add_apply, inner_add_right]
  map_smul' c T := by simp only [ContinuousLinearMap.smul_apply, inner_smul_right,
    RingHom.id_apply, smul_eq_mul]

noncomputable def generalCreationTensor :
    CoarseTensor (GroupHilbert I →L[ℂ] GroupHilbert I) →ₗ[ℂ]
      (ListHilbert I →L[ℂ] ListHilbert I) :=
  coarseSandwich (headAmplificationHom I) (creation I)

noncomputable def generalAnnihilationTensor :
    CoarseTensor (GroupHilbert I →L[ℂ] GroupHilbert I) →ₗ[ℂ]
      (ListHilbert I →L[ℂ] ListHilbert I) :=
  coarseSandwich (headAmplificationHom I) (star (creation I))

noncomputable def generalGaussianTensor :
    CoarseTensor (GroupHilbert I →L[ℂ] GroupHilbert I) →ₗ[ℂ]
      (ListHilbert I →L[ℂ] ListHilbert I) :=
  coarseSandwich (headAmplificationHom I) (semicircularOperator I)

theorem generalCreationTensor_gram {J : Type*} (s : Finset J)
    (a b : J → (GroupHilbert I →L[ℂ] GroupHilbert I)) :
    star (generalCreationTensor I (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i))) *
      generalCreationTensor I (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i)) =
    headAmplificationHom I (∑ i ∈ s, ∑ j ∈ s,
      pointedHeadState I (star (a i) * a j) • (star (b i) * b j)) := by
  simpa only [generalCreationTensor, map_sum, coarseSandwich_tmul, map_smul, map_mul,
    mul_smul_comm, smul_mul_assoc, mul_one] using
    sandwich_creation_sum_gram s (headAmplificationHom I) (creation I) (pointedHeadState I)
      (fun T => creation_head_compression_inner T) a b

theorem generalAnnihilationTensor_gram {J : Type*} (s : Finset J)
    (a b : J → (GroupHilbert I →L[ℂ] GroupHilbert I)) :
    generalAnnihilationTensor I (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i)) *
      star (generalAnnihilationTensor I (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i))) =
    headAmplificationHom I (∑ i ∈ s, ∑ j ∈ s,
      pointedHeadState I (b i * star (b j)) • (a i * star (a j))) := by
  simpa only [generalAnnihilationTensor, map_sum, coarseSandwich_tmul, map_smul, map_mul,
    mul_smul_comm, smul_mul_assoc, mul_one] using
    sandwich_annihilation_sum_gram s (headAmplificationHom I) (creation I) (pointedHeadState I)
      (fun T => creation_head_compression_inner T) a b

theorem generalCreationTensor_norm {J : Type*} (s : Finset J)
    (a b : J → (GroupHilbert I →L[ℂ] GroupHilbert I)) :
    ‖generalCreationTensor I (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i))‖ =
      Real.sqrt ‖∑ i ∈ s, ∑ j ∈ s,
        pointedHeadState I (star (a i) * a j) • (star (b i) * b j)‖ :=
  let L := generalCreationTensor I (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i))
  (Real.sqrt_mul_self (norm_nonneg L)).symm.trans
    (congrArg Real.sqrt ((CStarRing.norm_star_mul_self (x := L)).symm.trans
      ((congrArg norm (generalCreationTensor_gram I s a b)).trans (headAmplification_norm _))))

theorem generalAnnihilationTensor_norm {J : Type*} (s : Finset J)
    (a b : J → (GroupHilbert I →L[ℂ] GroupHilbert I)) :
    ‖generalAnnihilationTensor I (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i))‖ =
      Real.sqrt ‖∑ i ∈ s, ∑ j ∈ s,
        pointedHeadState I (b i * star (b j)) • (a i * star (a j))‖ :=
  let R := generalAnnihilationTensor I (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i))
  (Real.sqrt_mul_self (norm_nonneg R)).symm.trans
    (congrArg Real.sqrt ((CStarRing.norm_self_mul_star (x := R)).symm.trans
      ((congrArg norm (generalAnnihilationTensor_gram I s a b)).trans (headAmplification_norm _))))

theorem generalGaussianTensor_decomposition
    (U : CoarseTensor (GroupHilbert I →L[ℂ] GroupHilbert I)) :
    generalGaussianTensor I U = generalCreationTensor I U + generalAnnihilationTensor I U :=
  coarseSandwich_add_target _ _ _ U

theorem intrinsicRowColumnSize_head_operators
    (U : CoarseTensor (GroupHilbert I →L[ℂ] GroupHilbert I)) :
    intrinsicRowColumnSize (pointedHeadState I) U =
      ‖generalCreationTensor I U‖ + ‖generalAnnihilationTensor I U‖ :=
  match TensorProduct.exists_finset U with
  | ⟨s, hs⟩ => hs ▸
    (intrinsicRowColumnSize_sum (pointedHeadState I) s Prod.fst (fun p => unop p.2)).trans
      (congrArg₂ (fun x y : ℝ => x + y)
        (generalCreationTensor_norm I s Prod.fst (fun p => unop p.2)).symm
        (generalAnnihilationTensor_norm I s Prod.fst (fun p => unop p.2)).symm)

theorem generalGaussianTensor_norm_le
    (U : CoarseTensor (GroupHilbert I →L[ℂ] GroupHilbert I)) :
    ‖generalGaussianTensor I U‖ ≤ intrinsicRowColumnSize (pointedHeadState I) U :=
  (congrArg norm (generalGaussianTensor_decomposition I U)).trans_le
    ((norm_add_le _ _).trans_eq (intrinsicRowColumnSize_head_operators I U).symm)

end CStarAbsorption
