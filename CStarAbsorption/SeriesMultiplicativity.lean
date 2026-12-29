import CStarAbsorption.IteratedLeibniz
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Multiplicativity of the convergent ambient derivation series -/
namespace CStarAbsorption
open Finset
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

omit [CompleteSpace B] in
theorem ambientDerivationSeries_coefficient_mul (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b) (ι : A →ₗᵢ[ℂ] B)
    (hι : ∀ a b, ι (a * b) = ι a * ι b) (z : ℂ) (a b : A) (n : ℕ) :
    (z ^ n / (n.factorial : ℂ)) • ι ((D ^ n) (a * b)) =
      ∑ ij ∈ antidiagonal n,
        ((z ^ ij.1 / (ij.1.factorial : ℂ)) • ι ((D ^ ij.1) a)) *
        ((z ^ ij.2 / (ij.2.factorial : ℂ)) • ι ((D ^ ij.2) b)) := by
  rw [Module.End.pow_apply, derivation_iterate_mul D hD]
  simp only [map_sum, map_nsmul, Finset.smul_sum]
  apply sum_congr rfl
  rintro ⟨i, j⟩ hij
  have hn := mem_antidiagonal.mp hij
  dsimp at hn ⊢
  rw [hι, ← Module.End.pow_apply, ← Module.End.pow_apply,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [← hn, exponential_binomial_coefficient]
  rw [smul_mul_smul_comm]

theorem ambientDerivationSeries_mul (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b) (ι : A →ₗᵢ[ℂ] B)
    (hι : ∀ a b, ι (a * b) = ι a * ι b) (z : ℂ) (a b : A)
    (ha : Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : A → A)^[j] a‖))
    (hb : Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : A → A)^[j] b‖)) :
    ambientDerivationSeries D ι z (a * b) =
      ambientDerivationSeries D ι z a * ambientDerivationSeries D ι z b := by
  have ha' : Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • ι ((D ^ j) a)‖) := by
    simpa only [norm_smul, LinearIsometry.norm_map, Module.End.pow_apply] using ha
  have hb' : Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • ι ((D ^ j) b)‖) := by
    simpa only [norm_smul, LinearIsometry.norm_map, Module.End.pow_apply] using hb
  unfold ambientDerivationSeries
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha' hb']
  exact tsum_congr (fun n => ambientDerivationSeries_coefficient_mul D hD ι hι z a b n)

omit [CompleteSpace B] in
theorem ambientDerivationSeries_fixed (D : A →ₗ[ℂ] A) (ι : A →ₗᵢ[ℂ] B)
    (a : A) (ha : D a = 0) (z : ℂ) : ambientDerivationSeries D ι z a = ι a := by
  unfold ambientDerivationSeries
  rw [tsum_eq_single 0]
  · simp
  · intro j hj
    have hp : (D ^ j) a = 0 := Module.End.pow_map_zero_of_le
      (f := D) (k := 1) (Nat.one_le_iff_ne_zero.mpr hj) (by simpa using ha)
    simp only [hp, map_zero, smul_zero]

omit [CompleteSpace B] in
theorem ambientDerivationSeries_one (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b) (ι : A →ₗᵢ[ℂ] B)
    (hι : ι 1 = 1) (z : ℂ) : ambientDerivationSeries D ι z 1 = 1 := by
  rw [ambientDerivationSeries_fixed D ι 1 (wordDerivation_one D hD) z, hι]

noncomputable def ambientDerivationSeriesAlgHom (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b) (ι : A →ₗᵢ[ℂ] B)
    (hι : ∀ a b, ι (a * b) = ι a * ι b) (hιone : ι 1 = 1)
    (z : ℂ) (h : ∀ a, Summable
      (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : A → A)^[j] a‖)) : A →ₐ[ℂ] B where
  toFun := ambientDerivationSeries D ι z
  map_one' := ambientDerivationSeries_one D hD ι hιone z
  map_mul' a b := ambientDerivationSeries_mul D hD ι hι z a b (h a) (h b)
  map_zero' := (ambientDerivationSeriesLinear D ι z h).map_zero
  map_add' a b := ambientDerivationSeries_add D ι z a b (h a) (h b)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, ambientDerivationSeries_smul,
      ambientDerivationSeries_one D hD ι hιone z, Algebra.algebraMap_eq_smul_one]

variable [StarRing A] [StarRing B] [StarModule ℂ B] [ContinuousStar B]

noncomputable def ambientDerivationSeriesStarAlgHom (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (hDstar : ∀ a, D (star a) = star (D a)) (ι : A →ₗᵢ[ℂ] B)
    (hι : ∀ a b, ι (a * b) = ι a * ι b) (hιone : ι 1 = 1)
    (hιstar : ∀ a, ι (star a) = star (ι a)) (t : ℝ)
    (h : ∀ a, Summable
      (fun j => ‖((t : ℂ) ^ j / (j.factorial : ℂ)) • (D : A → A)^[j] a‖)) :
    A →⋆ₐ[ℂ] B where
  toAlgHom := ambientDerivationSeriesAlgHom D hD ι hι hιone (t : ℂ) h
  map_star' a := ambientDerivationSeries_real_star D ι hDstar hιstar t a

end CStarAbsorption
