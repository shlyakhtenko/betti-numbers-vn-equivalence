import Microstates.RotationRecovery
import Microstates.TraceGraph

namespace Microstates.RotationMap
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

theorem extend (t : ℝ) :
    ∃ θ : AdaptedLimit.past G m t ≃⋆ₐ[ℂ] B c t,
      (∀ a, (state (H G)).positiveMap (θ a).val = (state (H G)).positiveMap a.val) ∧
      ∀ s (h : 0 ≤ s) (k : s ≤ t) i,
        (θ ⟨coord G s i,TimePast.mem _ _ h k i⟩).val = motion c s i := by
  have hc := WickLimit.complete (state (H G)) (traceGNSInclusion_surjective_of_normal
    (groupVonNeumannAlgebra (H G)) (state (H G)) (CanonicalTrace.normal (H G)))
  exact ClosedRotation.equiv (u := turns c) hc (BrownianLaw.law G m)
    (fun s _ i => CocyclePath.adapted c s i.1) (fun _ h i => coordinate c h i) t

def rotate (t : ℝ) : AdaptedLimit.past G m t →⋆ₐ[ℂ] Alg (H G) :=
  (B c t).subtype.comp ((extend c t).choose : AdaptedLimit.past G m t →⋆ₐ[ℂ] B c t)

theorem trace (t : ℝ) (a : AdaptedLimit.past G m t) :
    (state (H G)).positiveMap (rotate c t a) = (state (H G)).positiveMap a.val :=
  (extend c t).choose_spec.1 a

theorem moves {s t : ℝ} (h : 0 ≤ s) (k : s ≤ t) (i : G × Fin m) :
    Maps (rotate c t) (coord G s i) (motion c s i) :=
  ⟨⟨coord G s i,TimePast.mem _ _ h k i⟩,rfl,(extend c t).choose_spec.2 s h k i⟩

theorem range (t : ℝ) : (rotate c t).range = B c t := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    exact ((extend c t).choose a).property
  intro x hx
  obtain ⟨a,ha⟩ := (extend c t).choose.surjective ⟨x,hx⟩
  exact ⟨a,congrArg Subtype.val ha⟩

end
end Microstates.RotationMap
