import Microstates.ChannelImage
import Microstates.OrbitGeneration
import Microstates.RotationPullback

namespace Microstates.ChannelPullback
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


open IdentityNoise
variable (t : ℝ)
local notation "P" => AdaptedLimit.past G m t
local notation "E" => Classical.choose (RotationMap.extend c t)

def back : B c t →⋆ₐ[ℂ] Alg (H G) :=
  (AdaptedLimit.past G m t).subtype.comp ((E).symm : B c t →⋆ₐ[ℂ] P)

theorem maps (a : B c t) :
    Maps (RotationMap.rotate c t) (back c t a) a.val :=
  ⟨(E).symm a,rfl,congrArg Subtype.val ((E).apply_symm_apply a)⟩

theorem trace (a : B c t) :
    (state (H G)).positiveMap (back c t a) = (state (H G)).positiveMap a.val := by
  have h := (RotationMap.extend c t).choose_spec.1 ((E).symm a)
  exact h.symm.trans (congrArg (fun x : B c t => (state (H G)).positiveMap x.val) ((E).apply_symm_apply a))

theorem movement {s : ℝ} (hs : 0 ≤ s) (he : s ≤ t) (i : G × Fin m) :
    Maps (back c t) (motion c s i) (coord G s i) := by
  let a : P := ⟨coord G s i,TimePast.mem _ _ hs he i⟩
  exact ⟨E a,(RotationMap.extend c t).choose_spec.2 s hs he i,
    congrArg Subtype.val ((E).symm_apply_apply a)⟩

def first := TimePast.W (state (H G)) (fun s (j : Fin m) => motion c s (1,j)) t

theorem channel (a : B c t) : back c t a ∈ start G m t ↔ a.val ∈ first c t := by
  constructor
  · intro h
    refine ChannelImage.transport (τ := state (H G)) (t := t)
      (S := fun s (j : Fin m) => BrownianNoise.motion G j s)
      (T := fun s (j : Fin m) => motion c s (1,j))
      (RotationMap.trace c t) ?_ h (maps c t a)
    intro s hs he j
    dsimp only
    rw [← at_one]
    exact RotationMap.moves c hs he (1,j)
  · intro h
    refine ChannelImage.transport (τ := state (H G)) (t := t)
      (T := fun s (j : Fin m) => BrownianNoise.motion G j s)
      (S := fun s (j : Fin m) => motion c s (1,j))
      (trace c t) ?_ h ⟨a,rfl,rfl⟩
    intro s hs he j
    dsimp only
    rw [← at_one]
    exact movement c t hs he (1,j)

end
end Microstates.ChannelPullback
