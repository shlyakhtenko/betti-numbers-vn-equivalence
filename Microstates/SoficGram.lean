import Microstates.SoficPairs
import Microstates.FoxSpectral

namespace Microstates.SoficGram
open SoficNet SoficPairs Complementation PositiveMatrix FunctionalCutoff Blocks
open scoped InnerProductSpace ComplexOrder
noncomputable section
variable {G : Type} [Group G] [DecidableEq G] {n k : ℕ}
    (D : Matrix (Fin k) (Fin n) (MonoidAlgebra ℤ G))

theorem entry (i : Fin k) (j : Fin n) (x : GroupHilbert G) :
    op D (PiLp.single 2 j x) i = IntegralRows.evaluate (D i j) x := by
  change IntegralRows.row (D i) (PiLp.single 2 j x) = _
  rw [IntegralRows.row_apply,Fintype.sum_eq_single j,PiLp.single_eq_same]
  intro t ht
  rw [PiLp.single_eq_of_ne _ ht,map_zero]

theorem formula (i j : Fin n) :
    block (gram (op D)) i j =
      ∑ t, star (IntegralRows.evaluate (D t i)) * IntegralRows.evaluate (D t j) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [block,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left,adjoint_proj_apply,adjoint_proj_apply,
    gram,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,PiLp.inner_apply,
    ContinuousLinearMap.sum_apply,inner_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [entry,entry,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem diagonal (T : W G n →L[ℂ] W G n) (i : Fin n) :
    groupVectorFunctional (block T i i) =
      ⟪FoxSpectral.basis G n i,T (FoxSpectral.basis G n i)⟫_ℂ := by
  rw [groupVectorFunctional,block_apply,FoxSpectral.basis,PiLp.inner_apply,
    Fintype.sum_eq_single i,PiLp.single_eq_same]
  intro t ht
  rw [PiLp.single_eq_of_ne _ ht,inner_zero_left]

end
end Microstates.SoficGram
