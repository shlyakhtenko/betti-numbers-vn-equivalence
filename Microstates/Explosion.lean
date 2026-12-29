import Microstates.ChaosCoefficient
import Microstates.ChaosRecursion
import Microstates.MildIdentity
import Microstates.RotatedChaos
import Microstates.MildRecovery


namespace Microstates.Explosion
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

open scoped ENNReal

theorem zero_iff {A : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
    {D : StarSubalgebra ℂ A} {x : A} {p : ℝ≥0∞} (ht : TraceProjection.FaithfulTrace τ)
    (he : ∃ E : A →ₗ[ℂ] A, IsExpectation τ D E)
    (h : p = ENNReal.ofReal (distanceSq τ D x)) : p = 0 ↔ x ∈ D := by
  obtain ⟨E,hE⟩ := he
  rw [h, ENNReal.ofReal_eq_zero, ← distanceSq_eq_zero_iff hE ht.nonneg ht.faithful x]
  exact ⟨fun h => le_antisymm h (distanceSq_nonneg D ht.nonneg x),fun h => h.le⟩

variable [Countable G] (hc : ∀ j, IsRegularCocycle (c j)) (hr : ∀ j g h, (c j g h).im = 0)
include hc hr
theorem recursion : RotatedChaos.Recursion c := by
  intro n g t ht
  exact ChaosRecursion.recursion J (ChaosPast.inner_eq (state (H G)))
    (RotationCauchy.faithful _) (RotatedLaw.law c) c (U c)
    (fun s _ => CocyclePath.adapted c s) (ChaosCoefficient.value c) (fun _ _ _ => rfl)
    (fun n g h t ht => ChaosCoefficient.right c hc n g h ht) (ChaosCoefficient.continuous c)
    (ChaosCoefficient.bounded c) (MildIdentity.mild c hr g) n t ht

theorem count (n : ℕ) (g : G) {t : ℝ} (ht : 0 ≤ t) :
    SplitDistribution.law c g t ht (some n) = RotatedChaos.p c n g t :=
  (SplitCounts.unique c (RotatedChaos.p c) (RotatedChaos.initial c hr) (recursion c hc hr) n g t ht).symm

theorem distance (g : G) {t : ℝ} (ht : 0 ≤ t) :
    SplitDistribution.law c g t ht none =
      ENNReal.ofReal (distanceSq (state (H G)).positiveMap.toLinearMap (B c t) (U c t g)) :=
  RotatedChaos.defect c hr (recursion c hc hr) g t ht

theorem recovery (g : G) {t : ℝ} (ht : 0 ≤ t) :
    SplitDistribution.law c g t ht none = 0 ↔ U c t g ∈ B c t :=
  zero_iff (x := U c t g) (D := B c t) (RotationCauchy.faithful (state (H G)))
    (TraceBall.expectation (state (H G)) (TimePast.raw (motion c) t) (AllTimes.complete G))
    (distance c hc hr g ht)

end
end Microstates.Explosion
