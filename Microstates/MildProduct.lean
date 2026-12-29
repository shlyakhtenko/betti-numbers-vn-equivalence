import Microstates.UnitaryMean
import Microstates.MildEndpoint

namespace Microstates.MildProduct
open MildLimit MildDamping DyadicLimit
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

def sums (t : ℝ) (n : ℕ) :=
  MildSum.integral (inc (path G w) t n) (weights t (‖w‖^2/2) n) (2^n)

include ht

theorem estimate (n : ℕ) :
    ‖J ((approx G w ht n).val - decay (t*(‖w‖^2/2)) • (1:Alg (H G)) - sums G w t n)‖ ≤
      MildBound.error (state (H G)) (2^n) (t/2^n*(‖w‖^2/2)) (Real.sqrt (t/2^n)*(2*‖w‖)) := by
  have h0 : 0 ≤ mesh t n 0 := by simp
  have hv (i : ℕ) : (state (H G)).positiveMap
      (inc (path G w) t n i * inc (path G w) t n i) =
      -2 * ((t/2^n*(‖w‖^2/2) : ℝ):ℂ) := by
    rw [(DriverVariance.increment G w ht n i).2]
    push_cast
    ring
  exact MildEndpoint.estimate (state (H G)) (family G m (mesh t n))
    (ProductGrid.free G m _ (strict ht n) h0) (GridFactor.slice G m)
    (GridFactor.separateSlice G m) (inc (path G w) t n)
    (GridFactor.inside G _ w (strict ht n) h0)
    (fun i => (DriverVariance.increment G w ht n i).1)
    (ProductGrid.skew G _ w (strict ht n) h0) n ht (by positivity) hv (DyadicUnitary.size G w ht n)

theorem limit : Tendsto (fun n => J (sums G w t n)) atTop
    (𝓝 (J ((V G w t).val - decay (t*(‖w‖^2/2)) • (1:Alg (H G))))) := by
  have he := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (estimate G w ht)
      (vanish (state (H G)) ht.le (‖w‖^2/2) (2*‖w‖)))
  have h := ((DyadicLimit.limit G w ht).sub_const
    (J (decay (t*(‖w‖^2/2)) • (1:Alg (H G))))).sub he
  simpa only [map_sub,sub_sub_cancel,sub_zero] using h

end
end Microstates.MildProduct
