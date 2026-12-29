import Microstates.DyadicLimit
import Microstates.SplitLinear

namespace Microstates.DyadicVariation
open CStarAbsorption NormedSpace
open scoped ComplexOrder
noncomputable section

theorem linear {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {x : A} (hx : x ∈ skewAdjoint A) (v : A) (r : ℝ)
    (h : dist (WordFlow.inclusion τ (exp x)) (WordFlow.inclusion τ v) ≤ r) :
    ‖WordFlow.inclusion τ (v - 1 - x)‖ ≤ r + ‖WordFlow.inclusion τ‖ * ‖x‖^2 := by
  rw [show v - 1 - x = (v - exp x) + (exp x - 1 - x) by abel,map_add]
  apply (norm_add_le _ _).trans
  rw [dist_comm,dist_eq_norm,← map_sub] at h
  exact add_le_add h (((WordFlow.inclusion τ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (SplitLinear.error hx) (norm_nonneg _)))

open scoped Topology
open DyadicMesh NormedSpace DriverPath ProductGrid
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation
open scoped ComplexOrder
set_option maxHeartbeats 1600000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable (G : Type) [Group G] {m : ℕ}

variable (w : Space (G × Fin m)) {t : ℝ} (ht : 0 < t)

local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))

open DyadicLimit DyadicUnitary

theorem scalar (t a b k z : ℝ) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hs : z ≤ Real.sqrt t * k) :
    Real.sqrt (2 * (a * t * k^2)^2) / (1 - Real.sqrt (1/2)) + b * z^2 ≤
      (Real.sqrt 2 * (a * k^2) / (1 - Real.sqrt (1/2)) + b * k^2) * t := by
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hs 2) hb))
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq (by positivity),
    mul_pow (Real.sqrt t),Real.sq_sqrt ht.le]
  exact le_of_eq (by ring)

def constant :=
  Real.sqrt 2 * (‖BlockProduct.tr (state (H G))‖ * (2 * ‖w‖)^2) / (1 - Real.sqrt (1/2)) +
    ‖WordFlow.inclusion (state (H G))‖ * (2 * ‖w‖)^2

include ht in
theorem first :
    ‖J ((V G w t).val - 1 - Complex.I • path G w t)‖ ≤ constant G w * t := by
  have e : delta G (mesh t 0) w 0 = Complex.I • path G w t := by
    simp [delta,mesh,DriverPath.zero]
  have hx := skew G (mesh t 0) w (strict ht 0) (by simp) 0
  rw [e] at hx
  have hs := size G w ht 0 0
  rw [e,pow_zero,div_one] at hs
  have h := linear (state (H G)) hx _ _ (distance G w ht)
  exact h.trans (scalar t ‖BlockProduct.tr (state (H G))‖ ‖WordFlow.inclusion (state (H G))‖
    (2 * ‖w‖) _ ht (norm_nonneg (BlockProduct.tr (state (H G))))
    (norm_nonneg (WordFlow.inclusion (state (H G)))) (norm_nonneg (Complex.I • path G w t)) hs)

end
end Microstates.DyadicVariation
