import Microstates.FoxDerivative
import Microstates.Twist

namespace Microstates.FoxColumns
open PositiveMatrix RightAction JacobianSecant JacobianTuple PositiveRelators GroupLetters GroupWords Complementation
open scoped ComplexOrder
attribute [local instance] Microstates.Regular.regularAction
noncomputable section
variable {G A : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {m k : ℕ}
    (q : FreeGroup (Fin m) →* G) (u : G →* A) (hu : ∀ a, star (u a) = u a⁻¹)

def col (j : Fin (m+m)) : Vec φ (m+m) →L[ℂ] φ.GNS :=
  (RightAction.op φ ht (u (doubled q (FreeGroup.of j))⁻¹)).comp
    (JacobianSecant.diff φ ht (cart q u) (cart q u) (letter m j))

theorem apply (j : Fin (m+m)) (v : Vec φ (m+m)) :
    col φ ht q u j v = direction φ ht q u v j := by
  rw [col,ContinuousLinearMap.comp_apply,derivative,direction]

include hu in
theorem energy (v : Vec φ (m+m)) :
    ∑ j, ‖col φ ht q u j v‖^2 = 2 * ‖v‖^2 := by
  simp only [apply,direction,Twist.isometry u hu φ ht]
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_add,Fin.sum_univ_add,← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [signed,Fin.append_left,Fin.append_right,neg_smul,← sub_eq_add_neg]
  rw [parallelogram_law_with_norm ℂ,norm_smul,Complex.norm_I,one_mul]

omit [Group G] in
theorem bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : Fin (m+m) → φ.GNS →L[ℂ] GroupHilbert G)
    (hb : ∀ y, ∑ i, ‖b i y‖^2 ≤ ‖y‖^2 / 2)
    (L : Fin k → H →L[ℂ] φ.GNS) (v : H) (hv : ∑ j, ‖L j v‖^2 ≤ 2 * ‖v‖^2) :
    ∑ i, ‖ColumnCut.columns (fun j => (b i).comp (L j)) v‖^2 ≤ ‖v‖^2 := by
  simp only [ColumnCut.norm,ContinuousLinearMap.comp_apply]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun j _ => hb (L j v)) ?_
  rw [← Finset.sum_div]
  linarith

end
end Microstates.FoxColumns
