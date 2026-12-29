import Microstates.RotatedBounds
import Microstates.ChaosExpectation
import Microstates.ScalarChaos
import Microstates.MildRecovery


namespace Microstates.RotatedChaos
open GlobalAction
open AllTimes
open FiltrationAction ActionLaw
open RotationChain
open PrefixPair PairTest
open ActionCandidate DyadicLimit
open FreeComplements CocycleWeights BrownianOrbit
open RotationRecovery TraceGraph
open RotationMoments
open JointRotation CommonRefinement RotatedGrid RotatedLimit CocyclePath
open DyadicUnitary Filter
open scoped Topology
open DyadicMesh NormedSpace DriverPath ProductGrid
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation
open scoped ComplexOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
set_option maxHeartbeats 1600000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)

open Laplacian CocycleRates
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000


open ChaosParseval TraceDistance SplitCounts SplitDistribution FirstSplit
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))

theorem dense (t : ℝ) :
    ((allLayers (motion c) t).map J).topologicalClosure =
      ((B c t).toSubalgebra.toSubmodule.map J).topologicalClosure :=
  ChaosPast.dense (state (H G)) (RotatedLaw.law c)
    (RotatedBounds.adjoint c) (RotatedBounds.holder c) (RotatedLimit.zero c) t

theorem distance (g : G) (t : ℝ) :
    ‖J (U c t g) - proj J (allLayers (motion c) t) (J (U c t g))‖^2 =
      distanceSq (state (H G)).positiveMap.toLinearMap (B c t) (U c t g) :=
  ChaosExpectation.of_exists (state (H G)) (D := B c t) (P := allLayers (motion c) t)
    (TraceBall.expectation (state (H G)) (TimePast.raw (motion c) t) (AllTimes.complete G))
    (dense c t) (U c t g)

def p := ChaosDefect.mass (S := motion c) J (U c)

theorem initial [Countable G] (hr : ∀ j g h, (c j g h).im = 0)
    (g : G) (t : ℝ) (ht : 0 ≤ t) : p c 0 g t = atom c g t := by
  unfold p ChaosDefect.mass
  rw [ChaosParseval.scalar J (ChaosPast.inner_eq (state (H G))) (state (H G)).normalized]
  have h := ScalarChaos.scalar c hr g ht
  rw [exact_count, prob] at h
  exact h.symm

def Recursion : Prop :=
  ∀ n g t, 0 ≤ t → p c (n+1) g t = FirstSplit.step c g (fun h s =>
      SplitCounts.conv (fun i => p c i h s) (fun i => p c i (h⁻¹ * g) s) n) t

theorem defect [Countable G] (hr : ∀ j g h, (c j g h).im = 0) (h : Recursion c)
    (g : G) (t : ℝ) (ht : 0 ≤ t) :
    explosion c g t = ENNReal.ofReal (distanceSq (state (H G)).positiveMap.toLinearMap (B c t) (U c t g)) := by
  classical
  have hv : ‖J (U c t g)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← RotationCauchy.sq, square_unitary (state (H G)).normalized (CocyclePath.unit c t g), one_pow]
  rw [← distance]
  exact ChaosDefect.missing J (ChaosPast.inner_eq (state (H G)))
    (RotationCauchy.faithful _) (IncrementLaw.increments (RotationCauchy.faithful _)
      (RotatedLaw.law c)) c (U c) g t hv
    (fun n => SplitCounts.unique c (p c) (initial c hr) h n g t ht)

end
end Microstates.RotatedChaos
