import Microstates.FlowModel
import Microstates.NoiseLower

namespace Microstates.FlowHost
open FlowModel CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower BoundedClosure
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable (G : Type) [Group G]

set_option maxHeartbeats 2200000 in
theorem total (D : StarSubalgebra ℂ (Alg (H G))) (hg : ∀ g, image G g ∈ D)
    (hs : ∀ n, noise G n ∈ D) : ∀ a, a ∈ MomentClosure.close (state (H G)) D :=
  (NoiseGenerators.family G).choose_spec.2.2.2 D
    (fun g => inc _ _ (hg g)) (fun n => inc _ _ (hs n))

set_option maxHeartbeats 2200000 in
def model : Model (state (H G)) (image G) (noise G) where
  adj := NoiseHost.inv G
  trace := NoiseHost.reg G
  symmetric := NoiseLower.symmetric G
  standard := NoiseLower.standard G
  pieces := NoiseHost.pieces G
  free := NoiseHost.independent G
  base := NoiseGenerators.base_mem G
  noise := NoiseLower.mem G
  total := total G
  onto := traceGNSInclusion_surjective_of_normal (groupVonNeumannAlgebra (H G))
    (state (H G)) (CanonicalTrace.normal (H G))

end
end Microstates.FlowHost
