import Microstates.ShiftPast

namespace Microstates.ActionCandidate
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



def fixed (g : G) (j : Fin m) (_ : G) := c j g

def alpha (g : G) (t : ℝ) : AdaptedLimit.past G m t →⋆ₐ[ℂ] Alg (H G) :=
  (RotationMap.rotate (fixed c g) t).comp (ShiftPast.move m g t)

theorem trace (g : G) (t : ℝ) (a : AdaptedLimit.past G m t) :
    (state (H G)).positiveMap (alpha c g t a) = (state (H G)).positiveMap a.val :=
  (RotationMap.trace (fixed c g) t (ShiftPast.move m g t a)).trans
    (BrownianOrbit.trace G g a.val)

theorem adapted (g : G) (t : ℝ) (a : AdaptedLimit.past G m t) :
    alpha c g t a ∈ AdaptedLimit.past G m t := by
  apply RotationRecovery.included (fixed c g) t
  rw [← RotationMap.range]
  exact ⟨ShiftPast.move m g t a,rfl⟩

theorem moves (g : G) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (i : G × Fin m) :
    Maps (alpha c g t) (coord G s i) (motion (fixed c g) s (g*i.1,i.2)) := by
  let a : AdaptedLimit.past G m t := ⟨coord G s i,TimePast.mem _ _ hs ht i⟩
  refine ⟨a,rfl,?_⟩
  have h : Maps (RotationMap.rotate (fixed c g) t) (coord G s (g*i.1,i.2))
      (alpha c g t a) := ⟨ShiftPast.move m g t a,ShiftPast.shift g s i,rfl⟩
  exact h.unique (RotationMap.moves _ hs ht _)

theorem compatible (g : G) {s t : ℝ} (hst : s ≤ t) {x y : Alg (H G)}
    (h : Maps (alpha c g s) x y) : Maps (alpha c g t) x y :=
  GraphConsistency.agree (τ := state (H G)) (S := coord G (m := m))
    (trace c g s) (trace c g t) hst
    (fun _ hr he i => ⟨_,moves c g hr he i,moves c g hr (he.trans hst) i⟩) h

end
end Microstates.ActionCandidate
