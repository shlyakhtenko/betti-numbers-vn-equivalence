import Microstates.RegularCrossed
import Microstates.BrownianAction

namespace Microstates.BrownianCrossed
open ActionLaw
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


open CrossedEmbedding RegularCrossed Fubini
open scoped Classical
variable (hc : ∀ j, IsRegularCocycle (c j)) (t : ℝ)
local notation "P" => AdaptedLimit.past G m t

def inclusion (G : Type) [Group G] (m : ℕ) (t : ℝ) :
    AdaptedLimit.past G m t →⋆ₐ[ℂ] (GroupHilbert (H G) →L[ℂ] GroupHilbert (H G)) :=
  (groupVonNeumannAlgebra (H G)).toStarSubalgebra.subtype.comp (AdaptedLimit.past G m t).subtype

def twisted (g : G) : P := ⟨U c t g,CocyclePath.adapted c t g⟩

theorem unit (g : G) : twisted c t g ∈ unitary P :=
  ⟨Subtype.ext (CocyclePath.unit c t g).1,Subtype.ext (CocyclePath.unit c t g).2⟩

local notation "β" => BrownianAction.action c hc t

local instance closed (G : Type) [Group G] (m : ℕ) (t : ℝ) :
    IsClosed (AdaptedLimit.past G m t : Set (Alg (H G))) :=
  isClosed_of_closure_subset (fun _ h => TimePast.closed (state (H G))
    (coord G (m := m)) h)

set_option synthInstance.maxHeartbeats 160000 in
theorem embedding (ht : 0 ≤ t) :
    RegularCrossed.Embeds (inclusion G m t) β (1 : H G) (twisted c t) :=
  RegularCrossed.embedding (inclusion G m t) β (1 : H G) (twisted c t) (unit c t)
    (fun g h => Subtype.ext (BrownianAction.cocycle c hc t ht g h))

end
end Microstates.BrownianCrossed
