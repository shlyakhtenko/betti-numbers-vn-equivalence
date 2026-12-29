import Microstates.BrownianQuotient
import Microstates.TraceBall
import Microstates.FutureLaw
import Microstates.LocalMild

namespace Microstates.MildRecovery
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


variable {F : Finset G} {K : ℝ}
    (hgen : Subgroup.closure (F : Set G) = ⊤) (hF : ∀ g ∈ F, g⁻¹ ∈ F)
    (hc : ∀ j, IsRegularCocycle (c j)) (hK : 0 ≤ K)
    (ho : weighted (fun h => ∑ g ∈ F, row c g h) ≤ K • generators F)
    (hm : ∀ g ∈ F, BrownianRecovery.Mild (state (H G)).positiveMap.toLinearMap (motion c) (U c) c g)

include hgen hF hc hK ho hm

theorem membership {t : ℝ} (ht : 0 ≤ t) (g : G) : U c t g ∈ B c t := by
  have he (s : ℝ) : ∃ E : Alg (H G) →ₗ[ℂ] Alg (H G), TraceDistance.IsExpectation (state (H G)).positiveMap.toLinearMap (B c s) E :=
    TraceBall.expectation (state (H G)) (TimePast.raw (motion c) s) (AllTimes.complete G)
  choose P hP using he
  exact LocalMild.membership (P := P) (RotationCauchy.faithful (state (H G)))
    (RotatedLaw.law c) (FutureLaw.future (state (H G)) (RotatedLaw.law c))
    (fun s _ => RotationRecovery.included c s) (fun s _ => hP s)
    (fun s _ => GraphClosure.closed (state (H G)) (TimePast.raw (motion c) s))
    (fun s _ => CocyclePath.adapted c s) (fun s _ => CocyclePath.unit c s)
    (fun _ hs => BrownianQuotient.law c hc hs)
    (fun i => TimeFuture.continuous (state (H G)) (CocyclePath.continuous c i))
    hgen hF hc hK ho hm ht g

theorem filtration (t : ℝ) : AdaptedLimit.past G m t = B c t :=
  RotationRecovery.equal c (fun _ hs _ => membership c hgen hF hc hK ho hm hs)

end
end Microstates.MildRecovery
