import Microstates.OrbitCovariance

namespace Microstates.RotatedProduct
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


open ChannelPullback IdentityNoise BoundedClosure
variable (t : ℝ)
local notation "E" => Classical.choose (RotationMap.extend c t)
local notation "R" => (state (H G))

theorem sub : first c t ≤ B c t := by
  apply IdentityBlocks.extend
  apply StarAlgebra.adjoin_le
  rintro _ ⟨s,hs,ht,j,rfl⟩
  exact TimePast.mem R (motion c) hs ht (1,j)

def channel := ((first c t).comap (B c t).subtype).map (back c t)

theorem channel_eq : channel c t = start G m t := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := StarSubalgebra.mem_map.mp hx
    exact (ChannelPullback.channel c t a).mpr ha
  intro x hx
  have h : x ∈ (back c t).range := by
    rw [OrbitCovariance.range]
    exact IdentityNoise.sub G m t hx
  obtain ⟨a,rfl⟩ := h
  exact StarSubalgebra.mem_map.mpr ⟨a,(ChannelPullback.channel c t a).mp hx,rfl⟩

def crossed := algebra R (groupPart G ⊔ (back c t).range)

theorem identification :
    Free (state (H G)).positiveMap.toLinearMap
      (IdentityBlocks.pair (groupPart G) (channel c t)) ∧
    crossed c t = algebra R (groupPart G ⊔ channel c t) ∧
    groupPart G ≤ crossed c t := by
  rw [channel_eq]
  have h : crossed c t = OrbitGeneration.join G m t := by
    unfold crossed
    rw [OrbitCovariance.range]
    exact OrbitGeneration.generated G m t
  exact ⟨IdentityNoise.free G m t,h,h.symm ▸ OrbitGeneration.group G m t⟩

end
end Microstates.RotatedProduct
