import Microstates.AllTimes

namespace Microstates.GlobalAction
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
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))











variable (hc : ∀ j, IsRegularCocycle (c j))

theorem trace (g : G) (x : ambient G m) :
    (state (H G)).positiveMap (AllTimes.action c hc g x).val =
      (state (H G)).positiveMap x.val :=
  (extends_action c hc).1 g x

theorem invariant (g : G) (t : ℝ) (x : ambient G m) :
    (AllTimes.action c hc g x).val ∈ AdaptedLimit.past G m t ↔ x.val ∈ AdaptedLimit.past G m t :=
  FiltrationAction.invariant _ (AllTimes.mono G m) _ (extends_action c hc) g t x

theorem rotated (g : G) (t : ℝ) (x : ambient G m) :
    (AllTimes.action c hc g x).val ∈ B c t ↔ x.val ∈ B c t := by
  apply FiltrationAction.subInvariant (state (H G)) (AllTimes.mono G m)
    (BrownianAction.action c hc) (extends_action c hc) t (RotationRecovery.included c t)
  intro k a ha
  exact RotationStable.preserves c hc k le_rfl ha ⟨a,rfl,rfl⟩

def liftAt (G : Type) [Group G] (m : ℕ) (t : ℝ) :
    AdaptedLimit.past G m t →⋆ₐ[ℂ] ambient G m :=
  FiltrationAction.embed (state (H G)) (AllTimes.mono G m) t

def pathUnit (t : ℝ) (g : G) : ambient G m :=
  liftAt G m t ⟨U c t g,CocyclePath.adapted c t g⟩

def rotatedMotion (t : ℝ) (i : G × Fin m) : ambient G m :=
  liftAt G m t ⟨motion c t i,RotatedLimit.adapted c t i⟩

theorem restrict (g : G) (t : ℝ) (x : AdaptedLimit.past G m t) :
    (AllTimes.action c hc g (liftAt G m t x)).val = (BrownianAction.action c hc t g x).val :=
  congrArg Subtype.val ((extends_action c hc).2 g t x)

theorem shifted (g : G) {t : ℝ} (ht : 0 ≤ t) (i : G × Fin m) :
    AllTimes.action c hc g (rotatedMotion c t i) = rotatedMotion c t (g*i.1,i.2) :=
  Subtype.ext ((restrict c hc g t ⟨motion c t i,RotatedLimit.adapted c t i⟩).trans
    (BrownianAction.shifted c hc t ht le_rfl g i))

theorem unit (t : ℝ) (g : G) : pathUnit c t g ∈ unitary (ambient G m) :=
  ⟨Subtype.ext (CocyclePath.unit c t g).1,Subtype.ext (CocyclePath.unit c t g).2⟩

theorem cocycle {t : ℝ} (ht : 0 ≤ t) (g h : G) :
    pathUnit c t (g*h) = pathUnit c t g * AllTimes.action c hc g (pathUnit c t h) :=
  Subtype.ext ((BrownianAction.cocycle c hc t ht g h).trans
    (congrArg (fun y => U c t g * y)
      (restrict c hc g t ⟨U c t h,CocyclePath.adapted c t h⟩).symm))

end
end Microstates.GlobalAction
