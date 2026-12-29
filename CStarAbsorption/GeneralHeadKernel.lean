import CStarAbsorption.GeneralGaussianOperators
import CStarAbsorption.SemicircularPolynomials

/-! Vacuum and annihilation-kernel identities for general centered head operators. -/
namespace CStarAbsorption
open Complementation
variable {I : Type*} [One I]

theorem pointed_head_vacuum (T : GroupHilbert I →L[ℂ] GroupHilbert I) :
    headAmplification T (vacuum I) = tailEmbedding I [] (T (groupDelta 1)) := by
  simpa only [tailEmbedding_delta] using
    headAmplification_tailEmbedding T [] (groupDelta (1 : I))

theorem annihilation_head_vacuum (T : GroupHilbert I →L[ℂ] GroupHilbert I) :
    star (creation I) (headAmplification T (vacuum I)) = 0 := by
  rw [pointed_head_vacuum, general_annihilation_singleton_sector]

theorem centered_head_creation_kernel (T : GroupHilbert I →L[ℂ] GroupHilbert I)
    (hT : pointedHeadState I T = 0) (ξ : ListHilbert I) :
    star (creation I) (headAmplification T (creation I ξ)) = 0 := by
  have h := DFunLike.congr_fun (creation_head_compression_inner T) ξ
  change inner ℂ (groupDelta 1) (T (groupDelta 1)) = 0 at hT
  simpa only [ContinuousLinearMap.mul_apply, hT, zero_smul,
    ContinuousLinearMap.zero_apply] using h

theorem head_vacuum_inner (T : GroupHilbert I →L[ℂ] GroupHilbert I) :
    inner ℂ (vacuum I) (headAmplification T (vacuum I)) = pointedHeadState I T := by
  rw [pointed_head_vacuum, vacuum, ← tailEmbedding_delta [] (1 : I),
    (tailEmbedding I []).inner_map_map]
  rfl

theorem head_creation_vacuum_inner (T : GroupHilbert I →L[ℂ] GroupHilbert I)
    (ξ : ListHilbert I) :
    inner ℂ (vacuum I) (headAmplification T (creation I ξ)) = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ (star (creation I) (star (headAmplification T) (vacuum I))) ξ = 0
  rw [← headAmplification_star, annihilation_head_vacuum, inner_zero_left]

theorem creation_vacuum_inner (ξ : ListHilbert I) :
    inner ℂ (vacuum I) (creation I ξ) = 0 := by
  simpa only [headAmplification_one, ContinuousLinearMap.one_apply] using
    head_creation_vacuum_inner (1 : GroupHilbert I →L[ℂ] GroupHilbert I) ξ

theorem positive_wick_kernel_range (ξ : ListHilbert I)
    (hξ : star (creation I) ξ = 0) (n : ℕ) :
    ∃ η : ListHilbert I, wickOperator I (n + 1) ξ = creation I η := by
  exact ⟨(creation I ^ n) ξ, by
    rw [wickOperator_on_kernel ξ hξ, pow_succ', ContinuousLinearMap.mul_apply]⟩

end CStarAbsorption
