import Microstates.ChannelPullback
import Microstates.PullbackEstimate
import Microstates.TraceEmbedding

namespace Microstates.OrbitCovariance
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


open ChannelPullback IdentityNoise
open scoped Classical

theorem copy (G : Type) [Group G] :
    ∃ f : Alg G →⋆ₐ[ℂ] Alg (H G), Function.Injective f ∧
      (∀ a, (state (H G)).positiveMap (f a) = groupVectorFunctional a.val) ∧
      (∀ g, f (regular G g).val = image G g) ∧ f.range = groupPart G :=
  TraceEmbedding.extend (state (H G)) (image G) (AllTimes.complete G)
    (NoiseHost.inv G) (NoiseHost.reg G)

variable (t : ℝ)
local notation "E" => Classical.choose (RotationMap.extend c t)

theorem range : (back c t).range = AdaptedLimit.past G m t := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    exact ((E).symm a).property
  intro x hx
  exact ⟨E ⟨x,hx⟩,congrArg Subtype.val ((E).symm_apply_apply ⟨x,hx⟩)⟩

theorem injective : Function.Injective (back c t) :=
  fun _ _ h => (E).symm.injective (Subtype.ext h)

theorem orthogonal (g : G) (hg : g ≠ 1) (a : B c t) :
    (state (H G)).positiveMap (back c t a * image G g) = 0 :=
  NoiseKernel.orthogonal G g hg _ (PullbackEstimate.kernel G m t ((E).symm a).property)

theorem action (hc : ∀ j, IsRegularCocycle (c j)) (g : G) (a : B c t) :
    ∃ b : B c t, Maps (alpha c g t) a.val b.val ∧
      back c t b = image G g * back c t a * image G g⁻¹ := by
  let x : AdaptedLimit.past G m t := ⟨a.val,RotationRecovery.included c t a.property⟩
  have h : Maps (alpha c g t) a.val (alpha c g t x) := ⟨x,rfl,rfl⟩
  let b : B c t := ⟨_,RotationStable.preserves c hc g le_rfl a.property h⟩
  have k := RotationPullback.equivariant c g (ChannelPullback.maps c t a) h hc
  refine ⟨b,h,?_⟩
  exact (RotationPullback.inject c (ChannelPullback.maps c t b) k).trans
    (BrownianOrbit.formula G g _)

end
end Microstates.OrbitCovariance
