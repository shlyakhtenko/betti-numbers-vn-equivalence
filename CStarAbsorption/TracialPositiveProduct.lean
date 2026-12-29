import CStarAbsorption.TraceLeftMultiplication

/-! The trace of a product of positive elements is nonnegative. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem tracialState_mul_nonneg (φ : FaithfulTracialState B) (a b : B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ φ.positiveMap (a * b) := by
  let s := CFC.sqrt b
  have hs : star s = s := (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq
  have hsq : s * s = b := CFC.sqrt_mul_sqrt_self b hb
  have hp : 0 ≤ φ.positiveMap (star s * a * s) :=
    φ.positiveMap.map_nonneg (star_left_conjugate_nonneg ha s)
  have he : φ.positiveMap (star s * a * s) = φ.positiveMap (a * b) := by
    rw [hs, mul_assoc, φ.tracial s (a * s), mul_assoc, hsq]
  exact he ▸ hp

end CStarAbsorption
