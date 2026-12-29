import CStarAbsorption.PolynomialRepresentatives
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-! # Bounded normalization preserves algebraic generation -/
namespace CStarAbsorption
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

noncomputable def normalizedGenerator (x : B) : B := (‖x‖ : ℂ)⁻¹ • x

theorem normalizedGenerator_norm_le (x : B) : ‖normalizedGenerator x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [normalizedGenerator, hx]
  · have hn := norm_smul_inv_norm (𝕜 := ℂ) hx
    have hn' : ‖normalizedGenerator x‖ = 1 := by
      simpa only [normalizedGenerator, Complex.ofReal_inv] using hn
    exact hn'.le

theorem normalizedGenerator_recover (x : B) : (‖x‖ : ℂ) • normalizedGenerator x = x := by
  by_cases hx : x = 0
  · simp [normalizedGenerator, hx]
  · have hn : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    simp only [normalizedGenerator, smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem normalizedGenerators_adjoin {I : Type*} (x : I → B) :
    Algebra.adjoin ℂ (Set.range (fun i => normalizedGenerator (x i))) =
      Algebra.adjoin ℂ (Set.range x) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro a ⟨i, rfl⟩
    exact (Algebra.adjoin ℂ (Set.range x)).smul_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _
  · apply Algebra.adjoin_le
    rintro a ⟨i, rfl⟩
    rw [← normalizedGenerator_recover (x i)]
    exact (Algebra.adjoin ℂ (Set.range (fun i => normalizedGenerator (x i)))).smul_mem
      (Algebra.subset_adjoin (Set.mem_range_self i)) _

theorem normalizedGenerator_derivative_zero (D : B →ₗ[ℂ] B) (x : B) (hx : D x = 0) :
    D (normalizedGenerator x) = 0 := by
  simp only [normalizedGenerator, map_smul, hx, smul_zero]

end CStarAbsorption
