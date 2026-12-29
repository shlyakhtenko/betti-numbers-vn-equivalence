import Microstates.DyadicPrefix
import Microstates.MixedIncrement
import Microstates.ProductFusion

namespace Microstates.FusionStep
open BlockProduct SplitRefinement ProductFusion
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

local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))

variable (z : Space (G × Fin m))
include ht

theorem combined (n : ℕ) :
    product (coarse (inc (path G w) t n) (inc (path G (z-w)) t n)) (2^n) =
      (approx G z ht n).val := by
  change _ = product (fun i => exp (inc (path G z) t n i)) (2^n)
  congr 1
  funext i
  rw [coarse,← MixedIncrement.difference G w ht z n i,← add_assoc,add_neg_cancel,zero_add]

theorem pair (n i : ℕ) :
    ‖inc (path G w) t n i‖ * ‖inc (path G z) t n i‖ ≤
      t / 2^n * ((2*‖w‖)*(2*‖z‖)) := by
  refine (mul_le_mul (DyadicUnitary.size G w ht n i) (DyadicUnitary.size G z ht n i)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (by positivity : 0 ≤ t/2^n)]

omit ht in
def both (t : ℝ) (n : ℕ) :=
  product (fine (inc (path G w) t n) (inc (path G (z-w)) t n)) (2^n)

theorem unitary (n : ℕ) : both G w z t n ∈ _root_.unitary (Alg (H G)) := by
  letI : NormedAlgebra ℚ (Alg (H G)) := .restrictScalars ℚ ℂ _
  have hs (u : Space (G × Fin m)) (i : ℕ) :=
    exp_mem_unitary_of_mem_skewAdjoint (ProductGrid.skew G (mesh t n) u (strict ht n) (by simp) i)
  exact SplitRefinement.unit _ (fun i => mul_mem (hs w i) (hs (z-w) i)) _

theorem estimate (n : ℕ) :
    ‖(state (H G)).positiveMap (both G w z t n * star (approx G z ht n).val) - 1‖ ≤
      (‖tr (state (H G))‖ * t * (2*((2*‖w‖)*(2*‖z-w‖))))^2 * (1/2:ℝ)^n := by
  letI : Nontrivial (Alg (H G)) := ⟨1,0,fun h => by
    have e := (state (H G)).normalized
    rw [h,map_zero] at e
    exact zero_ne_one e⟩
  rw [← combined G w ht z,← DyadicMesh.scale]
  have h0 : 0 ≤ mesh t n 0 := by simp
  refine BlockProduct.estimate (state (H G)) _ (ProductGrid.free G m (mesh t n) (strict ht n) h0)
    (GridFactor.slice G m) (GridFactor.separateSlice G m) _ _ _
    (fun i _ => GridFactor.inside G _ w (strict ht n) h0 i)
    (fun i _ => GridFactor.inside G _ (z-w) (strict ht n) h0 i)
    (ProductGrid.skew G _ w (strict ht n) h0)
    (ProductGrid.skew G _ (z-w) (strict ht n) h0) _ ?_
  intro i _
  refine (pair G w ht (z-w) n i).trans_eq ?_
  rw [pow_succ]
  field_simp

end
end Microstates.FusionStep
