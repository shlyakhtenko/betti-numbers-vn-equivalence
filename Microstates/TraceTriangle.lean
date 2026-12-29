import Microstates.DyadicTrace

namespace Microstates.TraceTriangle
open CStarAbsorption
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem triangle {x y z : A} (hx : x ∈ unitary A) (hy : y ∈ unitary A) (hz : z ∈ unitary A) :
    ‖τ.positiveMap (x * star z) - 1‖ ≤
      2 * (‖τ.positiveMap (x * star y) - 1‖ + ‖τ.positiveMap (y * star z) - 1‖) := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (J (z-y)) (J (x-y))
  rw [traceHilbertInclusion_inner] at h
  change ‖τ.positiveMap (star (z-y) * (x-y))‖ ≤ _ at h
  rw [τ.tracial,map_sub (J),map_sub (J),← dist_eq_norm,← dist_eq_norm,dist_comm (J x)] at h
  have e : τ.positiveMap (x * star z) - 1 = τ.positiveMap ((x-y)*star (z-y)) +
      ((τ.positiveMap (x * star y) - 1) + (τ.positiveMap (y * star z) - 1)) := by
    rw [star_sub,sub_mul,mul_sub,mul_sub,(Unitary.mem_iff.mp hy).2,
      map_sub,map_sub,map_sub,τ.normalized]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h (norm_add_le _ _)).trans ?_)
  nlinarith [DyadicTrace.gap τ hx hy,DyadicTrace.gap τ hy hz,
    sq_nonneg (dist (J z) (J y) - dist (J y) (J x))]

end
end Microstates.TraceTriangle
