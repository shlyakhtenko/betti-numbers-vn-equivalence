import Microstates.MildWeights

namespace Microstates.MildDriver
open FiniteChange MildWeights
open MildLimit MildDamping DyadicPrefix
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

include ht

theorem original_limit (n : ℕ) : Tendsto (fun F => original F (coord G) (z w t)
    (fun s => (V G w s).val) t n) atTop (𝓝 (MildPath.actual G w t n)) := by
  unfold original StepIsometry.integral MildPath.actual
  refine tendsto_finsetSum _ fun k _ => ?_
  let a := mesh t n k
  let b := mesh t n (k+1)
  have ha : 0 ≤ a := by unfold a mesh; positivity
  have hb : a < b := strict ht n (Nat.lt_succ_self k)
  have h : HasSum (fun i => w i • (coord G b i - coord G a i))
      (path G w b - path G w a) := by
    rw [DriverPath.diff G w ha hb]
    exact series G w ha hb
  have e := (((h.const_smul Complex.I).mul_right (V G w a).val).const_smul
    (decay ((t-a)*(‖w‖^2/2))))
  change HasSum (fun i => StepIsometry.piece (coord G) a b i (z w t a i) 1 (V G w a).val)
    (decay ((t-a)*(‖w‖^2/2)) • ((Complex.I • (path G w b - path G w a)) * (V G w a).val))
  simpa only [StepIsometry.piece,z,one_mul,← Complex.coe_smul,mul_smul,smul_mul_assoc] using e

end
end Microstates.MildDriver
