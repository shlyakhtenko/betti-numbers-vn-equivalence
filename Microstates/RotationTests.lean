import Microstates.ShiftProduct
import Microstates.PairIdentification
import Microstates.DyadicSpan
import Microstates.PrefixPair
import Microstates.PrefixNoise

namespace Microstates.RotationTests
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





variable (g : G) {t : ℝ} (ht : 0 < t)

abbrev Good (ht : 0 < t) := Test (state (H G)) (layers G m t)
  (twists G (weight c g) ht) (RotationMap.rotate (fixed c g) t)

include ht
theorem coordinate_test (d k : ℕ) (hk : k ≤ 2^d) (i : G × Fin m) :
    Good c g ht (coord G (mesh t d k) i) := by
  have hs : 0 ≤ mesh t d k := by unfold mesh; positivity
  have he := AdaptedLimit.mesh_le d k hk ht.le
  refine ⟨_,RotationMap.moves (fixed c g) hs he i,_,
    PrefixNoise.limit (fixed c g) ht d k hk i,?_⟩
  filter_upwards [eventually_ge_atTop d] with n hn
  have en : mesh t n (PrefixNoise.index d k n) = mesh t d k := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [PrefixNoise.scale,StoppedNoise.endpoint]
  have h := GridLaw.step (AdaptedLimit.past G m) (coord G (m := m)) (mesh t n)
    (PrefixTurn.turn G (weight c g) ht n) i (PrefixNoise.index d k n)
  have hz : coord G 0 i = 0 := by rw [coord,BrownianNoise.zero,map_zero]
  rw [en,DyadicMesh.zero,hz,sub_zero] at h
  exact NormPair.lift h

theorem dense (v : Space (G × Fin m)) (ε : ℝ) (he : 0 < ε) :
    ∃ z, Good c g ht z ∧ ‖J (z - (V G v t).val)‖ < ε := by
  obtain ⟨z,hz,h⟩ := DyadicSpan.dense G v ht ε he
  refine ⟨z,PairTest.span (Y := DyadicSpan.nodes G m t) ?_ hz,h⟩
  rintro _ ⟨d,k,hk,i,rfl⟩
  exact coordinate_test c g ht d k hk i

end
end Microstates.RotationTests
