import Microstates.BoundedClosure
import Microstates.RegularBase
import Microstates.StageIdentification

namespace Microstates.GeneratorDensity
open CStarAbsorption Complementation StageIdentification CanonicalTrace
  StageTests ThreeSteps WordAAP BoundedClosure
open scoped ComplexOrder Classical
noncomputable section
variable {I : Type}
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
set_option maxHeartbeats 1200000

theorem test (S : StarSubalgebra ℂ (Alg (FreeGroup I)))
    (h : ∀ i, (regular (FreeGroup I) (FreeGroup.of i)).val ∈
      MomentClosure.close (state (FreeGroup I)) S) :
    ∀ a ε, 0 < ε → ∃ y ∈ S, gap (state (FreeGroup I)) y a < ε := by
  let K := algebra (state (FreeGroup I)) S
  have all (g : FreeGroup I) : (regular (FreeGroup I) g).val ∈ K := by
    induction g using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact K.one_mem
    | of i => exact h i
    | inv_of i ih => rw [map_inv]; exact K.star_mem' ih
    | mul x y hx hy => rw [map_mul]; exact K.mul_mem hx hy
  intro a ε he
  obtain ⟨c,hc⟩ := RegularBase.total (FreeGroup I) a (Set.mem_univ _) _ (half_pos he)
  have hm : eval (regular (FreeGroup I)) c ∈ K := by
    unfold eval Finsupp.sum
    exact K.sum_mem fun g _ => K.smul_mem (all g) _
  obtain ⟨x,hx,hg⟩ := hm _ (half_pos he)
  exact ⟨x,hx,(triangle _ _ _ _).trans_lt ((add_lt_add hg hc).trans_eq (add_halves ε))⟩

end
end Microstates.GeneratorDensity
