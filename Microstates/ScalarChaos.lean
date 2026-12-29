import Microstates.SplitDistribution
import Microstates.CocyclePath
import Microstates.CocycleWeights
import Microstates.UnitaryCorrelation
import Microstates.ContinuousLimit
import Microstates.AdaptedLimit
import Microstates.DyadicVariation

namespace Microstates.ScalarChaos
open FreeComplements CocycleWeights CocycleRates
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
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)
open CocyclePath SplitDistribution SplitCounts FirstSplit HoldingLaw
theorem scalar [Countable G] (hr : ∀ j g h, (c j g h).im = 0)
    (g : G) {t : ℝ} (ht : 0 ≤ t) :
    law c g t ht (some 0) =
      ENNReal.ofReal (‖(state (H G)).positiveMap (U c t g)‖ ^ 2) := by
  rw [exact_count, prob, CocyclePath.mean c hr g ht, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, sq, ← Real.exp_add]
  unfold atom survival
  congr 2
  ring

end
end Microstates.ScalarChaos
