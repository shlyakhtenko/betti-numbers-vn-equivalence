import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Blocks of operators on a finite Hilbert direct sum

The block in row i, column j is the composite of the j-th coordinate inclusion,
the operator, and the i-th coordinate projection. No finite-dimensionality of
the individual Hilbert space is needed.
-/

namespace Microstates.Blocks
open ContinuousLinearMap

variable {F H : Type*} [Fintype F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

local notation "D" => PiLp 2 (fun _ : F => H)

/-- Matrix entry with values in the bounded operators on H. -/
noncomputable def block (T : D →L[ℂ] D) (i j : F) : H →L[ℂ] H :=
  (PiLp.proj 2 (fun _ : F => H) i).comp
    (T.comp (adjoint (PiLp.proj 2 (fun _ : F => H) j)))

theorem block_star (T : D →L[ℂ] D) (i j : F) :
    block (star T) i j = star (block T j i) := by
  simp only [block, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]

/-- The coordinate inclusion is the adjoint of the coordinate projection. -/
theorem adjoint_proj_apply [DecidableEq F] (j : F) (x : H) :
    adjoint (PiLp.proj 2 (𝕜 := ℂ) (fun _ : F => H) j) x = PiLp.single 2 j x := by
  apply ext_inner_right ℂ
  intro v
  rw [adjoint_inner_left, PiLp.inner_apply, Fintype.sum_eq_single j, PiLp.single_eq_same]
  · rfl
  · intro k hk
    rw [PiLp.single_eq_of_ne _ hk, inner_zero_left]

theorem block_apply [DecidableEq F] (T : D →L[ℂ] D) (i j : F) (x : H) :
    block T i j x = T (PiLp.single 2 j x) i := by
  rw [block, comp_apply, comp_apply, adjoint_proj_apply]
  rfl

omit [CompleteSpace H] [InnerProductSpace ℂ H] in
theorem sum_single [DecidableEq F] (x : D) :
    (∑ j : F, PiLp.single 2 j (x j) : D) = x := by
  apply PiLp.ext
  intro i
  rw [WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_eq_single i, PiLp.single_eq_same]
  exact fun j hj => PiLp.single_eq_of_ne' _ hj _

/-- Application to a vector is row-by-column multiplication. -/
theorem apply_eq_sum (T : D →L[ℂ] D) (x : D) (i : F) :
    T x i = ∑ j, block T i j (x j) := by
  classical
  calc
    T x i = T (∑ j : F, PiLp.single 2 j (x j)) i := by rw [sum_single]
    _ = _ := by simp only [map_sum, WithLp.ofLp_sum, Finset.sum_apply, block_apply]

theorem block_mul (T U : D →L[ℂ] D) (i j : F) :
    block (T * U) i j = ∑ k, block T i k * block U k j := by
  classical
  apply ContinuousLinearMap.ext
  intro x
  rw [block_apply, mul_apply, apply_eq_sum, ContinuousLinearMap.sum_apply]
  simp only [mul_apply, block_apply]

theorem block_ext {T U : D →L[ℂ] D} (h : ∀ i j, block T i j = block U i j) : T = U := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  simp only [apply_eq_sum T, apply_eq_sum U, h]

theorem block_one [DecidableEq F] (i j : F) :
    block (1 : D →L[ℂ] D) i j = if i = j then 1 else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [block_apply, one_apply, PiLp.single_apply]
  split <;> rfl

theorem block_add (T U : D →L[ℂ] D) (i j : F) :
    block (T + U) i j = block T i j + block U i j := by
  classical
  apply ContinuousLinearMap.ext
  intro x
  rw [add_apply, block_apply, block_apply, block_apply, add_apply]
  rfl

theorem block_zero (i j : F) : block (0 : D →L[ℂ] D) i j = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem block_sub (T U : D →L[ℂ] D) (i j : F) :
    block (T - U) i j = block T i j - block U i j := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem block_smul (a : ℂ) (T : D →L[ℂ] D) (i j : F) :
    block (a • T) i j = a • block T i j := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem norm_block_le (T : D →L[ℂ] D) (i j : F) : ‖block T i j‖ ≤ ‖T‖ := by
  classical
  apply opNorm_le_bound _ (norm_nonneg T)
  intro x
  rw [block_apply]
  exact (PiLp.norm_apply_le _ _).trans ((T.le_opNorm _).trans_eq (by rw [PiLp.norm_single]))

end Microstates.Blocks
