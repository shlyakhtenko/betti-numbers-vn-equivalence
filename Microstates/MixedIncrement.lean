import Microstates.UnitaryMean
import Microstates.MixedProduct

namespace Microstates.MixedIncrement
open BlockProduct DyadicLimit
open DyadicUnitary Filter
open scoped Topology
open DyadicMesh NormedSpace DriverPath ProductGrid
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable (G : Type) [Group G] {m : ℕ}

variable (w : Space (G × Fin m)) {t : ℝ} (ht : 0 < t)

variable (z : Space (G × Fin m))

include ht

theorem difference (n i : ℕ) :
    -inc (path G w) t n i + inc (path G z) t n i = inc (path G (z-w)) t n i := by
  have ha : 0 ≤ mesh t n i := by unfold mesh; positivity
  have hb := strict ht n (Nat.lt_succ_self i)
  simp only [inc,DriverPath.diff G _ ha hb,DriverPath.step,map_sub,smul_sub]
  exact (sub_eq_neg_add _ _).symm

theorem localBound (n i : ℕ) :
    ‖(state (H G)).positiveMap (star (exp (inc (path G w) t n i)) *
      exp (inc (path G z) t n i)) - EulerScalar.z (t * ‖z-w‖^2 / 2) n‖ ≤
      ‖tr (state (H G))‖ * (Real.sqrt (t / 2^n) * (4 * (‖w‖ + ‖z‖)))^3 := by
  let r := Real.sqrt (t / 2^n) * (2 * (‖w‖ + ‖z‖))
  have sw : inc (path G w) t n i ∈ skewAdjoint (Alg (H G)) :=
    ProductGrid.skew G (mesh t n) w (strict ht n) (by simp) i
  have sz : inc (path G z) t n i ∈ skewAdjoint (Alg (H G)) :=
    ProductGrid.skew G (mesh t n) z (strict ht n) (by simp) i
  have a : ‖-inc (path G w) t n i‖ ≤ r := by
    rw [norm_neg]
    exact (size G w ht n i).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)) (Real.sqrt_nonneg _))
  have b : ‖inc (path G z) t n i‖ ≤ r :=
    (size G z ht n i).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (norm_nonneg _)) (by norm_num)) (Real.sqrt_nonneg _))
  obtain ⟨hc,hv⟩ := DriverVariance.increment G (z-w) ht n i
  rw [← difference G w ht z n i] at hc hv
  have h := MixedExp.estimate (state (H G)) (neg_mem sw) sz a b hc
  rw [hv,UnitaryMean.scalar] at h
  rw [star_exp,skewAdjoint.mem_iff.mp sw]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (tr (state (H G)))))
  rw [show Real.sqrt (t / 2^n) * (4 * (‖w‖ + ‖z‖)) = 2*r by unfold r; ring,mul_pow 2 r 3]
  exact mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 2^3) (by unfold r; positivity : 0 ≤ r^3)

end
end Microstates.MixedIncrement
