import Microstates.RelativeRotation

namespace Microstates.RotationAction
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
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))








variable (hc : ∀ j, IsRegularCocycle (c j)) (g : G) {s t : ℝ}

include hc
theorem transport (d e : Fin m → G → GroupHilbert G) (i : G × Fin m) (h : G)
    (hd : ∀ r, U d r i.1 = U c r h) (he : ∀ r, U e r (g*i.1) = U c r (g*h))
    (hs : 0 ≤ s) (ht : s ≤ t) :
    Maps (alpha c g t) (motion d s i) (motion e s (g*i.1,i.2)) := by
  apply ActionCandidate.compatible c g ht
  rcases hs.eq_or_lt with rfl|hs
  · rw [RotatedLimit.zero,RotatedLimit.zero]
    exact TraceGraph.zero _
  refine RotationImage.transport (ActionCandidate.trace c g s) hs
    (RotatedLimit.adapted d s i) ?_ (fun r hr hle => moves c g hr hle i)
    (RelativeRotation.limit d hs i)
    (RelativeRotation.relative (fixed c g) e hs (g*i.1,i.2))
  intro r hr hle
  change Maps _ (U d r i.1) (star (U c r g) * U e r (g*i.1))
  rw [hd,he]
  exact ActionCandidate.compatible c g hle (ActionMultiplication.image c g h hc hr)

theorem shifted (i : G × Fin m) (hs : 0 ≤ s) (ht : s ≤ t) :
    Maps (alpha c g t) (motion c s i) (motion c s (g*i.1,i.2)) :=
  transport c hc g c c i i.1 (fun _ => rfl) (fun _ => rfl) hs ht

theorem successive (h : G) (i : G × Fin m) (hs : 0 ≤ s) (ht : s ≤ t) :
    Maps (alpha c g t) (motion (fixed c h) s (h*i.1,i.2))
      (motion (fixed c (g*h)) s (g*h*i.1,i.2)) := by
  rw [mul_assoc]
  exact transport c hc g (fixed c h) (fixed c (g*h)) (h*i.1,i.2) h
    (fun _ => rfl) (fun _ => rfl) hs ht

end
end Microstates.RotationAction
