import CStarAbsorption.CoarseTrace
import Mathlib.Analysis.CStarAlgebra.Classes

/-! Presentation-independent row and column Gram expressions on coarse tensors. -/
namespace CStarAbsorption
open MulOpposite
open scoped TensorProduct
variable {B : Type*} [CStarAlgebra B]

/-- Forget the opposite tag as a linear map, without claiming multiplicativity. -/
noncomputable def coarseToPlainTensor : CoarseTensor B →ₗ[ℂ] B ⊗[ℂ] B :=
  TensorProduct.map LinearMap.id (opLinearEquiv ℂ).symm.toLinearMap

noncomputable def plainPartialFirst (τ : B →ₗ[ℂ] ℂ) : B ⊗[ℂ] B →ₗ[ℂ] B :=
  (TensorProduct.lid ℂ B).toLinearMap.comp (TensorProduct.map τ LinearMap.id)

noncomputable def plainPartialSecond (τ : B →ₗ[ℂ] ℂ) : B ⊗[ℂ] B →ₗ[ℂ] B :=
  (TensorProduct.rid ℂ B).toLinearMap.comp (TensorProduct.map LinearMap.id τ)

noncomputable def intrinsicColumnGram (τ : B →ₗ[ℂ] ℂ) (U : CoarseTensor B) : B :=
  plainPartialFirst τ (star (coarseToPlainTensor U) * coarseToPlainTensor U)

noncomputable def intrinsicRowGram (τ : B →ₗ[ℂ] ℂ) (U : CoarseTensor B) : B :=
  plainPartialSecond τ (coarseToPlainTensor U * star (coarseToPlainTensor U))

noncomputable def intrinsicRowColumnSize (τ : B →ₗ[ℂ] ℂ) (U : CoarseTensor B) : ℝ :=
  Real.sqrt ‖intrinsicColumnGram τ U‖ + Real.sqrt ‖intrinsicRowGram τ U‖

theorem intrinsicColumnGram_sum (τ : B →ₗ[ℂ] ℂ) {I : Type*}
    (s : Finset I) (a b : I → B) :
    intrinsicColumnGram τ (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i)) =
      ∑ i ∈ s, ∑ j ∈ s, τ (star (a i) * a j) • (star (b i) * b j) := by
  simp [intrinsicColumnGram, coarseToPlainTensor, plainPartialFirst,
    star_sum, Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
  exact Finset.sum_comm

theorem intrinsicRowGram_sum (τ : B →ₗ[ℂ] ℂ) {I : Type*}
    (s : Finset I) (a b : I → B) :
    intrinsicRowGram τ (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i)) =
      ∑ i ∈ s, ∑ j ∈ s, τ (b i * star (b j)) • (a i * star (a j)) := by
  simp [intrinsicRowGram, coarseToPlainTensor, plainPartialSecond,
    star_sum, Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
  exact Finset.sum_comm

theorem intrinsicRowColumnSize_sum (τ : B →ₗ[ℂ] ℂ) {I : Type*}
    (s : Finset I) (a b : I → B) :
    intrinsicRowColumnSize τ (∑ i ∈ s, a i ⊗ₜ[ℂ] op (b i)) =
      Real.sqrt ‖∑ i ∈ s, ∑ j ∈ s, τ (star (a i) * a j) • (star (b i) * b j)‖ +
      Real.sqrt ‖∑ i ∈ s, ∑ j ∈ s, τ (b i * star (b j)) • (a i * star (a j))‖ :=
  congrArg₂ (fun c r : B => Real.sqrt ‖c‖ + Real.sqrt ‖r‖)
    (intrinsicColumnGram_sum τ s a b) (intrinsicRowGram_sum τ s a b)

end CStarAbsorption
