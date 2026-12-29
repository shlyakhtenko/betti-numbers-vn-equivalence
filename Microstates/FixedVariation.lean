import Microstates.RotationPullback
import Microstates.PullbackEstimate
import Microstates.MildIdentity

namespace Microstates.FixedVariation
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

open CocycleRates
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))

theorem exists_twist {F : Finset G} {K t : ℝ}
    (hgen : Subgroup.closure (F : Set G) = ⊤) (hF : ∀ g ∈ F, g⁻¹ ∈ F)
    (hc : ∀ j, IsRegularCocycle (c j)) (hr : ∀ j g h, (c j g h).im = 0) (hK : 0 ≤ K)
    (ho : Laplacian.weighted (fun h => ∑ a ∈ F, row c a h) ≤ K • Laplacian.generators F)
    (ht : 0 < t) :
    ∃ P : G → Alg (H G), Twist.Law (image G) P ∧ (∀ g, P g ∈ NoiseKernel.K G) ∧
      ∀ g ∈ F, ‖J (P g - 1 - Complex.I • path G (weight c g) t)‖ ≤
        (DyadicVariation.constant G (weight c g) +
          Real.sqrt (K * ∑ a ∈ F, ‖vec c a‖^2)) * t := by
  have ex (g : G) : ∃ x : AdaptedLimit.past G m t, RotationMap.rotate c t x = U c t g := by
    change U c t g ∈ (RotationMap.rotate c t).range
    rw [RotationMap.range]
    exact MildIdentity.membership c hgen hF hc hr hK ho ht.le g
  choose x hx using ex
  let P := fun g => (x g).val
  have hp (g : G) : Maps (RotationMap.rotate c t) (P g) (U c t g) := ⟨x g,rfl,hx g⟩
  exact ⟨P,RotationPullback.law c hc ht.le P hp,fun g => PullbackEstimate.kernel G m t
    (x g).property,fun g hg => PullbackEstimate.estimate c hr hc hK ho hg ht (hp g)⟩

end
end Microstates.FixedVariation
