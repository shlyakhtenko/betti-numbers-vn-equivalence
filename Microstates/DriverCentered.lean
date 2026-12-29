import Microstates.PrefixTurn
import Microstates.RotationCauchy

namespace Microstates.DriverCentered
open AdaptedLimit DyadicLimit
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

theorem centered {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) (d : Alg (H G)) (hd : d ∈ past G m a) :
    (state (H G)).positiveMap (d * (path G w b - path G w a)) = 0 := by
  classical
  let L := (state (H G)).positiveMap
  have hi := IncrementLaw.increments (RotationCauchy.faithful (state (H G))) (BrownianLaw.law G m)
  have limit := ((map_continuous L).tendsto _).comp
    ((DriverPath.series G w ha hb).mul_left d)
  rw [DriverPath.diff G w ha hb]
  apply tendsto_nhds_unique limit
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun f => ?_)
  change 0 = L (∑ i ∈ f, d * (w i • (coord G b i - coord G a i)))
  rw [map_sum]
  symm
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Complex.coe_smul,mul_smul_comm,map_smul]
  exact (congrArg ((w i : ℂ) • ·) (hi.centered i a b ha hb.le d hd)).trans (smul_zero _)

include ht in
theorem mesh_centered (n k : ℕ) (d : Alg (H G)) (hd : d ∈ past G m (mesh t n k)) :
    (state (H G)).positiveMap (d * inc (path G w) t n k) = 0 := by
  rw [inc,mul_smul_comm,map_smul,centered G w (by unfold mesh; positivity)
    (strict ht n (Nat.lt_succ_self k)) d hd,smul_zero]

end
end Microstates.DriverCentered
