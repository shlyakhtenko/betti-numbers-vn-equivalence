import Microstates.RotationHistory

namespace Microstates.RotatedLaw
open RotationMoments
open JointRotation CommonRefinement RotatedGrid RotatedLimit CocyclePath
open DyadicUnitary Filter
open scoped Topology
open DyadicMesh NormedSpace DriverPath ProductGrid
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))



theorem law : IncrementLaw.Law (state (H G)).positiveMap.toLinearMap
    (AdaptedLimit.past G m) (motion c) := by
  refine ⟨(BrownianLaw.law G m).mono,fun t _ i => RotatedLimit.adapted c t i,?_,?_,?_⟩
  · intro s t hs ht
    rcases ht.eq_or_lt with rfl|h
    · refine ⟨_,?_,RotationHistory.free c hs (show s < s+1 by linarith),?_⟩
      · rfl
      intro i
      rw [sub_self]
      exact zero_mem _
    refine ⟨_,?_,RotationHistory.free c hs h,?_⟩
    · rfl
    intro i
    exact StarAlgebra.subset_adjoin ℂ {motion c t i - motion c s i} (Set.mem_singleton _)
  · intro s t hs ht i
    have p := RotationGraph.sub (coordinate c (hs.trans ht) i) (coordinate c hs i)
    exact (RotationMoments.trace c p).trans ((BrownianLaw.law G m).centered s t hs ht i)
  intro s t hs ht i
  have p := RotationGraph.sub (coordinate c (hs.trans ht) i) (coordinate c hs i)
  exact (RotationMoments.trace c (p.adj.mul p)).trans ((BrownianLaw.law G m).variance s t hs ht i)

end
end Microstates.RotatedLaw
