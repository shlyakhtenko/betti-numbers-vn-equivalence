import Microstates.RotationMap
import Microstates.GraphConsistency

namespace Microstates.ShiftPast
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


theorem shift (g : G) (t : ℝ) (i : G × Fin m) :
    BrownianOrbit.act G g (coord G t i) = coord G t (g*i.1,i.2) := by
  unfold coord
  rw [BrownianOrbit.formula,BrownianOrbit.formula,BrownianOrbit.formula]
  simp only [mul_inv_rev,map_mul,mul_assoc]

theorem preserves {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (S : ℝ → I → A) (t : ℝ) (e : A ≃⋆ₐ[ℂ] A)
    (tr : ∀ a, τ.positiveMap (e a) = τ.positiveMap a)
    (h : ∀ s, ∀ i, ∃ j, e (S s i) = S s j) {x : A}
    (hx : x ∈ TimePast.W τ S t) : e x ∈ TimePast.W τ S t := by
  have le : TimePast.raw S t ≤ (TimePast.raw S t).comap (e : A →⋆ₐ[ℂ] A) := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨s,hs,ht,i,rfl⟩
    obtain ⟨j,hj⟩ := h s i
    change e (S s i) ∈ TimePast.raw S t
    rw [hj]
    exact StarAlgebra.subset_adjoin ℂ {z | ∃ a, 0 ≤ a ∧ a ≤ t ∧ ∃ k, S a k = z}
      ⟨s,hs,ht,j,rfl⟩
  intro ε hε
  obtain ⟨a,ha,hg⟩ := hx ε hε
  refine ⟨e a,le ha,?_⟩
  rw [ThreeSteps.gap,← map_sub]
  exact lt_of_eq_of_lt
    (traceHilbertInclusion_norm_of_traceHom τ τ (e : A →⋆ₐ[ℂ] A) tr (a-x)) hg

def move (m : ℕ) (g : G) (t : ℝ) :
    AdaptedLimit.past G m t →⋆ₐ[ℂ] AdaptedLimit.past G m t :=
  ((BrownianOrbit.act G g : Alg (H G) →⋆ₐ[ℂ] Alg (H G)).comp
    (AdaptedLimit.past G m t).subtype).codRestrict (AdaptedLimit.past G m t)
    (fun a => preserves (state (H G)) (coord G (m := m)) t (BrownianOrbit.act G g)
      (BrownianOrbit.trace G g) (fun s i => ⟨_,shift g s i⟩) a.property)

end
end Microstates.ShiftPast
