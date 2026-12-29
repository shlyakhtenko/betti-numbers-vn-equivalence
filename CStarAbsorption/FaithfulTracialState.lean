import CStarAbsorption.TraceCoreDensity
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-! # Faithful tracial states supply the trace Hilbert construction data -/
namespace CStarAbsorption

open scoped ComplexOrder

variable (B : Type*) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- A normalized positive complex-linear functional that is faithful and tracial. -/
structure FaithfulTracialState where
  positiveMap : B →ₚ[ℂ] ℂ
  normalized : positiveMap 1 = 1
  faithful : ∀ a, positiveMap (star a * a) = 0 → a = 0
  tracial : ∀ a b, positiveMap (a * b) = positiveMap (b * a)

variable {B}

noncomputable def faithfulTraceOfState (φ : FaithfulTracialState B) : FaithfulTraceData B where
  functional := φ.positiveMap.toLinearMap
  star_preserving a := map_star φ.positiveMap a
  positive a := (Complex.nonneg_iff.mp (φ.positiveMap.map_nonneg (star_mul_self_nonneg a))).1
  faithful := φ.faithful
  tracial := φ.tracial

theorem faithfulTraceOfState_continuous (φ : FaithfulTracialState B) :
    Continuous (faithfulTraceOfState φ).functional := map_continuous φ.positiveMap

end CStarAbsorption
