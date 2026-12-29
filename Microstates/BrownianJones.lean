import Microstates.BrownianQuotient
import Microstates.TraceBall

namespace Microstates.BrownianJones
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

open Laplacian TraceDistance
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000

def loss (D : StarSubalgebra ℂ (Alg (H G))) (t : ℝ) (g : G) :=
  distanceSq (state (H G)).positiveMap.toLinearMap D (U c t g)

theorem estimate (hc : ∀ j, IsRegularCocycle (c j)) {t : ℝ} (ht : 0 ≤ t)
    (D : StarSubalgebra ℂ (Alg (H G))) (hin : D ≤ AdaptedLimit.past G m t)
    (hclosed : BoundedClosure.algebra (state (H G)) D = D)
    (hi : ∀ g (x : ambient G m), (AllTimes.action c hc g x).val ∈ D ↔ x.val ∈ D)
    {μ : G → ℝ} {K : ℝ} {F : Finset G} (hs : Summable μ)
    (ho : weighted μ ≤ K • generators F) :
    (∀ g, loss c D t g⁻¹ = loss c D t g) ∧
    Summable (fun g => μ g * loss c D t g) ∧
    (∑' g, μ g * loss c D t g) ≤ K * ∑ g ∈ F, loss c D t g := by
  have hD := GraphClosure.closed (state (H G)) D
  have hE := TraceBall.expectation (state (H G)) D (AllTimes.complete G)
  rw [hclosed] at hD hE
  obtain ⟨E,he⟩ := hE
  have hq : QuotientDistance.Law (state (H G)).positiveMap.toLinearMap D (U c t) :=
    ActionQuotient.law (state (H G)) (AllTimes.action c hc) (pathUnit c t)
      (GlobalAction.trace c hc)
      (hin.trans (FiltrationAction.contains (state (H G)) (AllTimes.mono G m) t))
      hi (GlobalAction.unit c t) (GlobalAction.cocycle c hc ht)
  exact QuotientDistance.estimate (RotationCauchy.faithful (state (H G))) he
    (CocyclePath.unit c t) hq hD hs ho

end
end Microstates.BrownianJones
