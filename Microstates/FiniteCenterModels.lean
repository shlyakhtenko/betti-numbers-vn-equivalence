import Microstates.SummandModels
import Microstates.TraceChange

namespace Microstates.FiniteCenterModels
open MicrostateProfile CStarAbsorption OrbitInvariant OrbitRate
open scoped ComplexOrder
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H)
local instance (V : VonNeumannAlgebra H) : IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) :=
  vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V
local notation "A" => N.toStarSubalgebra
set_option maxHeartbeats 1200000

variable (fd : FiniteDimensional ℂ (Subalgebra.center ℂ N.toStarSubalgebra)) {n : ℕ}
    (X : Fin n → N.toStarSubalgebra) (φ : FaithfulTracialState N.toStarSubalgebra)
    (hx : ∀ i, IsSelfAdjoint (X i)) (hg : Generates φ.positiveMap X)
    (h : Approximable φ.positiveMap.toLinearMap X (Jung.cutoff X))
include fd hx hg h

theorem all (ψ : FaithfulTracialState A) :
    Approximable ψ.positiveMap.toLinearMap X (Jung.cutoff X) :=
  CentralModels.all N fd X φ (fun _ hp _ => SummandModels.piece φ hp hx hg h) ψ

theorem transfer (ψ : FaithfulTracialState A) :
    Bounded φ.positiveMap.toLinearMap X ↔ Bounded ψ.positiveMap.toLinearMap X :=
  TraceChange.iff_of_models N fd X
    (fun η => TraceMixture.models X (all N fd X φ hx hg h η)) φ ψ

end Microstates.FiniteCenterModels
