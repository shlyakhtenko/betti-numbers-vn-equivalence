import Microstates.GroupDimension
import Microstates.StageIdentification
import Microstates.OrbitInvariant
import Microstates.StageDensity

namespace Microstates.OrbitGroup
open OrbitInvariant TracialAction StageDensity

open CStarAbsorption CanonicalTrace Complementation StageIdentification DimensionLower
  GroupDimension Filter Topology MatrixTower QuotientLift
open scoped ComplexOrder Microstates.ProductOrder
noncomputable section

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

variable {G : Type} [Group G]
    {m : ℕ} (q : FreeGroup (Fin m) →* G) (hq : Function.Surjective q)

include hq

theorem generates : Generates (state G).positiveMap (X (GroupDimension.left G) q) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨c,hc⟩ := (StageDensity.dense G).exists_dist_lt (column x) he
  let y := StageTests.eval (regular G) c
  refine ⟨_,⟨y,?_,rfl⟩,?_⟩
  · unfold y StageTests.eval Finsupp.sum
    apply Subalgebra.sum_mem
    intro g _
    apply Subalgebra.smul_mem
    exact CartesianTuple.generates (GroupDimension.left G) CutPair.inv q hq g
  change dist (column x) (column y) < ε at hc
  rw [dist_eq_norm,← map_sub] at hc ⊢
  have h : ‖embed (state G).positiveMap (x-y)‖ = ‖column (x-y)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [TracialAction.norm_sq]
    exact groupVectorFunctional_square_re (x-y).val
  exact h.trans_lt hc

end
end Microstates.OrbitGroup
