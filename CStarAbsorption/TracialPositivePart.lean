import CStarAbsorption.TracialPositiveProduct
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Tactic.NoncommRing

/-! Positive-part truncation contracts L2 distance to positive targets. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem positivePart_square_expansion (x y : B) (hx : IsSelfAdjoint x) (hy : 0 ≤ y) :
    star (x - y) * (x - y) = star (x⁺ - y) * (x⁺ - y) +
      star x⁻ * x⁻ + y * x⁻ + x⁻ * y := by
  have hp := (CFC.posPart_nonneg x).isSelfAdjoint.star_eq
  have hn := (CFC.negPart_nonneg x).isSelfAdjoint.star_eq
  rw [star_sub, hx.star_eq, hy.isSelfAdjoint.star_eq, star_sub, hp,
    hy.isSelfAdjoint.star_eq, hn]
  have hcalc : (x⁺ - x⁻ - y) * (x⁺ - x⁻ - y) =
      (x⁺ - y) * (x⁺ - y) + x⁻ * x⁻ + y * x⁻ + x⁻ * y := by
    noncomm_ring [CFC.posPart_mul_negPart, CFC.negPart_mul_posPart]
  simpa only [CFC.posPart_sub_negPart x hx] using hcalc

theorem tracialPositivePart_square_le (φ : FaithfulTracialState B)
    (x y : B) (hx : IsSelfAdjoint x) (hy : 0 ≤ y) :
    (φ.positiveMap (star (x⁺ - y) * (x⁺ - y))).re ≤
      (φ.positiveMap (star (x - y) * (x - y))).re := by
  have he := congrArg (fun z : B => (φ.positiveMap z).re)
    (positivePart_square_expansion x y hx hy)
  simp only [map_add, Complex.add_re] at he
  have h0 := (Complex.le_def.mp
    (φ.positiveMap.map_nonneg (star_mul_self_nonneg x⁻))).1
  have h1 := (Complex.le_def.mp
    (tracialState_mul_nonneg φ y x⁻ hy (CFC.negPart_nonneg x))).1
  have h2 := (Complex.le_def.mp
    (tracialState_mul_nonneg φ x⁻ y (CFC.negPart_nonneg x) hy)).1
  simp only [Complex.zero_re] at h0 h1 h2
  linarith

theorem tracialPositivePart_norm_le (φ : FaithfulTracialState B)
    (x y : B) (hx : IsSelfAdjoint x) (hy : 0 ≤ y) :
    ‖tracePreHilbertEquiv (faithfulTraceOfState φ) (x⁺ - y)‖ ≤
      ‖tracePreHilbertEquiv (faithfulTraceOfState φ) (x - y)‖ := by
  have hn (a : B) : ‖tracePreHilbertEquiv (faithfulTraceOfState φ) a‖ ^ 2 =
      (φ.positiveMap (star a * a)).re :=
    norm_sq_eq_re_inner (𝕜 := ℂ) (tracePreHilbertEquiv (faithfulTraceOfState φ) a)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [hn] using tracialPositivePart_square_le φ x y hx hy

end CStarAbsorption
