import Microstates.IdentityBlocks
import Microstates.AdaptedLimit

namespace Microstates.IdentityNoise
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation DriverPath
  BlockPast BoundedClosure
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 2000000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable (G : Type) [Group G]
local notation "τ" => (state (H G))

def groupPart := algebra τ (StarAlgebra.adjoin ℂ (Set.range (image G)))
def start (m : ℕ) (t : ℝ) := TimePast.W τ (fun s (j : Fin m) => BrownianNoise.motion G j s) t

theorem field_mem (a : Space ℕ) :
    BrownianNoise.field G a ∈ block τ (pieces G) (Set.range some) := by
  apply BlockPast.limit
  have h := FieldSeries.hasSum τ (independent G) (NoiseLower.mem G)
    (standard G) (symmetric G) a
  apply isClosed_closure.mem_of_tendsto h
  filter_upwards with s
  apply subset_closure
  apply (block τ (pieces G) (Set.range some)).sum_mem
  intro i _
  rw [← Complex.coe_smul]
  exact (block τ (pieces G) (Set.range some)).smul_mem
    (BlockPast.inside τ (pieces G) (s := Set.range some) (i := some i) ⟨i,rfl⟩ (NoiseLower.mem G i)) _

theorem free (m : ℕ) (t : ℝ) :
    Free (state (H G)).positiveMap.toLinearMap (IdentityBlocks.pair (groupPart G) (start G m t)) := by
  apply IdentityBlocks.free τ (pieces G) (independent G)
  · apply StarAlgebra.adjoin_le
    rintro _ ⟨g,rfl⟩
    exact NoiseGenerators.base_mem G g
  · apply StarAlgebra.adjoin_le
    rintro _ ⟨s,_,_,j,rfl⟩
    exact field_mem G _

theorem at_one (m : ℕ) (s : ℝ) (j : Fin m) :
    coord G s (1,j) = BrownianNoise.motion G j s := by
  rw [coord,BrownianOrbit.formula]
  simp

theorem sub (m : ℕ) (t : ℝ) : start G m t ≤ AdaptedLimit.past G m t := by
  apply IdentityBlocks.extend
  apply StarAlgebra.adjoin_le
  rintro _ ⟨s,hs,ht,j,rfl⟩
  dsimp only
  rw [← at_one]
  exact TimePast.mem τ (coord G) hs ht (1,j)

end
end Microstates.IdentityNoise
