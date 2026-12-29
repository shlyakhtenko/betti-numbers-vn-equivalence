import Microstates.NoiseFlow

namespace Microstates.VelocityNorm
open TracialAction CStarAbsorption CanonicalTrace
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "E" => embed τ.positiveMap

theorem equal (x : A) : ‖E x‖ = ‖J x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (E x)), TracialAction.norm_sq,
    norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner]
  rfl

theorem error (ε : ℝ) (x y : A) {z : τ.positiveMap.GNS} (h : E y = z) :
    ‖E x - E 1 - ε • (Complex.I • z)‖ = ‖J (x - 1 - Complex.I • (ε • y))‖ := by
  rw [← equal, map_sub,map_sub,map_smul,← Complex.coe_smul ε y,map_smul,h,
    Complex.coe_smul,smul_comm Complex.I ε]

end
end Microstates.VelocityNorm
