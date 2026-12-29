import Microstates.RotationAction
import Microstates.ActionLaw

namespace Microstates.BrownianAction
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









variable (hc : ∀ j, IsRegularCocycle (c j)) (t : ℝ)

def action (hc : ∀ j, IsRegularCocycle (c j)) (t : ℝ) :
    ActionLaw.Actions G (AdaptedLimit.past G m t) :=
  ActionLaw.action (τ := state (H G)) (S := coord G (m := m)) (t := t)
    (fun g => alpha c g t) (fun g => ActionCandidate.adapted c g t)
    (fun g => ActionCandidate.trace c g t)
    (fun g h _ hr he i => ⟨_,_,moves c h hr he i,
      RotationAction.successive c hc g h i hr he, moves c (g*h) hr he i⟩)

theorem trace (g : G) (x : AdaptedLimit.past G m t) :
    (state (H G)).positiveMap (action c hc t g x).val = (state (H G)).positiveMap x.val :=
  ActionCandidate.trace c g t x

theorem compatible {s : ℝ} (hs : s ≤ t) (g : G) (x : AdaptedLimit.past G m s) :
    (action c hc t g ⟨x.val,TimePast.mono _ _ hs x.property⟩).val =
      (action c hc s g x).val := by
  have h : Maps (alpha c g t) x.val (action c hc s g x).val :=
    ActionCandidate.compatible c g hs ⟨x,rfl,rfl⟩
  exact (h.unique ⟨⟨x.val,TimePast.mono _ _ hs x.property⟩,rfl,rfl⟩).symm

theorem shifted {s : ℝ} (hs : 0 ≤ s) (he : s ≤ t) (g : G) (i : G × Fin m) :
    (action c hc t g ⟨motion c s i,TimePast.mono _ _ he (RotatedLimit.adapted c s i)⟩).val =
      motion c s (g*i.1,i.2) :=
  ((RotationAction.shifted c hc g i hs he).unique
    ⟨⟨_,TimePast.mono _ _ he (RotatedLimit.adapted c s i)⟩,rfl,rfl⟩).symm

theorem cocycle (ht : 0 ≤ t) (g h : G) :
    U c t (g*h) = U c t g * (action c hc t g ⟨U c t h,CocyclePath.adapted c t h⟩).val :=
  ActionMultiplication.multiplication c g h hc ht

end
end Microstates.BrownianAction
