import Microstates.CocycleWeights
import Microstates.UnitaryCorrelation
import Microstates.ContinuousLimit
import Microstates.AdaptedLimit
import Microstates.DyadicVariation

namespace Microstates.CocyclePath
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
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))

def U (t : ℝ) (g : G) := (DyadicLimit.V G (weight c g) t).val

theorem unit (t : ℝ) (g : G) : U c t g ∈ unitary (Alg (H G)) :=
  (DyadicLimit.V G (weight c g) t).property

theorem zero (g : G) : U c 0 g = 1 := by
  unfold U
  rw [DyadicLimit.zero]
  rfl

theorem adapted (t : ℝ) (g : G) : U c t g ∈ AdaptedLimit.past G m t :=
  AdaptedLimit.adapted G (weight c g) t

theorem kernel (t : ℝ) (g : G) : U c t g ∈ NoiseKernel.K G :=
  DyadicLimit.kernel G (weight c g) t

theorem continuous (g : G) : ContinuousOn (fun t => J (U c t g)) (Set.Ici 0) :=
  ContinuousLimit.continuous G (weight c g)

theorem variation (g : G) {t : ℝ} (ht : 0 < t) :
    ‖J (U c t g - 1 - Complex.I • path G (weight c g) t)‖ ≤
      DyadicVariation.constant G (weight c g) * t :=
  DyadicVariation.first G (weight c g) ht

variable (hr : ∀ j g h, (c j g h).im = 0)
include hr

theorem mean (g : G) {t : ℝ} (ht : 0 ≤ t) :
    (state (H G)).positiveMap (U c t g) = (Real.exp (-(t * ‖vec c g‖^2)/2) : ℂ) := by
  have e : ‖weight c g‖ = ‖vec c g‖ := CocycleWeights.norm _ (fun j h => hr j g h)
  rw [U,UnitaryMean.mean G _ _ ht,e,neg_div,Complex.ofReal_exp,Complex.ofReal_neg]

theorem correlation (hc : ∀ j, IsRegularCocycle (c j)) (g h : G) {t : ℝ} (ht : 0 ≤ t) :
    (state (H G)).positiveMap (star (U c t g) * U c t h) =
      (state (H G)).positiveMap (U c t (g⁻¹*h)) := by
  rw [mean c hr _ ht]
  unfold U
  rw [UnitaryCorrelation.correlation G _ _ _ ht,CocycleWeights.distance c hc hr,
    neg_div,Complex.ofReal_exp,Complex.ofReal_neg]

theorem defect (g : G) {t : ℝ} (ht : 0 ≤ t) :
    1 - ‖(state (H G)).positiveMap (U c t g)‖^2 =
      RotationEstimate.defect (‖vec c g‖^2) t := by
  rw [mean c hr g ht,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    sq,← Real.exp_add,add_halves,RotationEstimate.defect]

end
end Microstates.CocyclePath
