import Microstates.CornerChart
import Microstates.MinimalTrace

namespace Microstates.FrameTrace
open CornerChart MinimalTrace Complementation
noncomputable section
variable {G : Type*} [Group G] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) (M G)

def tr : Mat →ₗ[ℂ] ℂ where
  toFun a := ∑ i, τ (a i i)
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum]

theorem cycle (a b : Mat) : tr (a*b) = tr (b*a) := by
  change ∑ i, τ ((a*b) i i) = ∑ i, τ ((b*a) i i)
  simp only [Matrix.mul_apply,map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => cyclic _ _

theorem positive (a : Mat) (hn : a ≠ 0) : 0 < (tr (star a*a)).re := by
  have he : (tr (star a*a)).re = ∑ i, ∑ j, (τ (star (a j i)*a j i)).re := by
    change (∑ i, τ ((star a*a) i i)).re = _
    simp only [Matrix.mul_apply,map_sum,Complex.re_sum]
    rfl
  rw [he]
  have pos (i j : Fin n) : 0 ≤ (τ (star (a j i)*a j i)).re := by
    change 0 ≤ (groupVectorFunctional (star (a j i).val*(a j i).val)).re
    rw [groupVectorFunctional_square_re]
    exact sq_nonneg _
  have ex : ∃ i j, a j i ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext fun j i => h i j)
  obtain ⟨i,j,h⟩ := ex
  apply Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun l _ => pos k l)
  refine ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun l _ => pos i l) ⟨j,Finset.mem_univ _,?_⟩⟩
  change 0 < (groupVectorFunctional (star (a j i).val*(a j i).val)).re
  rw [groupVectorFunctional_square_re]
  apply sq_pos_of_ne_zero
  apply norm_ne_zero_iff.mpr
  intro hz
  apply h
  apply Subtype.ext
  apply (groupVectorFunctional_square_eq_zero_iff (a j i).property).mp
  rw [groupVectorFunctional_star_mul,hz,inner_zero_right]

end
end Microstates.FrameTrace
