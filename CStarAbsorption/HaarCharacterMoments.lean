import CStarAbsorption.ScalarRowColumn
import CStarAbsorption.ReducedGroup

/-! # Circle characters and infinite-order group moments -/
namespace CStarAbsorption

open MeasureTheory

theorem unitCircle_fourier_integral (n : ℤ) :
    (∫ z : UnitAddCircle, fourier n z) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  · rw [if_neg hn]
    exact integral_eq_zero_of_add_right_eq_neg (μ := (volume : Measure UnitAddCircle))
      (fourier_add_half_inv_index hn (by norm_num : (0 : ℝ) < 1))

theorem unitCircle_fourier_gram (m n : ℤ) :
    (∫ z : UnitAddCircle, star (fourier m z)*fourier n z) = if m = n then 1 else 0 := by
  have he : (fun z : UnitAddCircle => star (fourier m z)*fourier n z) =
      (fun z => fourier (-m+n) z) := by
    funext z
    rw [fourier_add, fourier_neg]
    rfl
  rw [he, unitCircle_fourier_integral]
  have h : -m+n = 0 ↔ m = n := by omega
  simp only [h]

theorem infiniteOrder_zpow_eq_one {G : Type*} [Group G] (g : G)
    (hg : orderOf g = 0) (n : ℤ) : g^n = 1 ↔ n = 0 := by
  rw [← orderOf_dvd_iff_zpow_eq_one, hg]
  simp

theorem canonicalTrace_infiniteOrder_character {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (n : ℤ) :
    canonicalTrace G (regularElement (g^n)) = ∫ z : UnitAddCircle, fourier n z := by
  simp only [canonicalTrace_regularElement, unitCircle_fourier_integral,
    infiniteOrder_zpow_eq_one g hg]

theorem characterMarginal_character_explicit (n : ℤ × ℤ) :
    characterMarginal (torusCharacter n) = if n.2 = 0 then (2 : ℂ) • fourier n.1 else 0 := by
  rw [characterMarginal_character, unitCircle_fourier_integral]
  split_ifs
  · simp only [mul_one]
  · simp only [mul_zero]
    change (0 : ℂ) • (fourier n.1 : C(UnitAddCircle, ℂ)) = 0
    exact zero_smul ℂ (fourier n.1 : C(UnitAddCircle, ℂ))

theorem canonicalTrace_character_sum {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (s : Finset ℤ) (c : ℤ → ℂ) :
    canonicalTrace G (∑ n ∈ s, c n • regularElement (g^n)) =
      ∫ z : UnitAddCircle, ∑ n ∈ s, c n*fourier n z := by
  rw [map_sum, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [map_smul, integral_const_mul, canonicalTrace_infiniteOrder_character g hg]
    rfl
  · intro n hn
    exact (continuous_circle_complex_integrable _ (fourier n).continuous).const_mul (c n)

end CStarAbsorption
