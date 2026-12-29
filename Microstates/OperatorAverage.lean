import Microstates.Averaging
import Microstates.Compression

/-!
# Operator averaging in Proposition 2.3

The dyadic series converges in operator norm, remains in the same order
interval, and has kernel equal to the intersection of the summands' kernels.
-/

namespace Microstates.OperatorAverage

open Averaging

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "M" => (H →L[ℂ] H)

/-- A positive operator below another positive operator vanishes on its kernel. -/
theorem apply_eq_zero_of_le {A B : M} (ha : 0 ≤ A) (hle : A ≤ B) {x : H} (hx : B x = 0) :
    A x = 0 := by
  obtain ⟨U, hu⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  have h := ((ContinuousLinearMap.le_def A B).mp hle).re_inner_nonneg_right x
  rw [hu, ContinuousLinearMap.sub_apply, hx, zero_sub, inner_neg_right, map_neg,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq, neg_nonneg] at h
  have hux : U x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  rw [hu, ContinuousLinearMap.mul_apply, hux, map_zero]

variable (T : ℕ → H →L[ℂ] H) {P : H →L[ℂ] H}
  (hP : IsStarProjection P) (hT : ∀ n, 0 ≤ T n ∧ T n ≤ P)

/-- The average indexed from zero, with first weight one half. -/
noncomputable def average : M := ∑' n, weight n • T n

include hP hT

theorem summable : Summable (fun n => weight n • T n) := by
  apply Summable.of_norm_bounded weight_sum.summable
  intro n
  rw [norm_smul_of_nonneg (weight_pos n).le]
  exact mul_le_of_le_one_right (weight_pos n).le
    ((CStarAlgebra.norm_le_norm_of_nonneg_of_le (hT n).1 (hT n).2).trans hP.norm_le)

theorem bounds : 0 ≤ average T ∧ average T ≤ P := by
  constructor
  · exact tsum_nonneg fun n => smul_nonneg (weight_pos n).le (hT n).1
  · have hp : HasSum (fun n => weight n • P) P := by
      simpa only [one_smul] using weight_sum.smul_const P
    exact hasSum_le (fun n => smul_le_smul_of_nonneg_left (hT n).2 (weight_pos n).le)
      (summable T hP hT).hasSum hp

theorem term_le (n : ℕ) : weight n • T n ≤ average T :=
  (summable T hP hT).le_tsum n fun m _ => smul_nonneg (weight_pos m).le (hT m).1

theorem apply_eq_zero {x : H} (hx : average T x = 0) (n : ℕ) : T n x = 0 := by
  have h := apply_eq_zero_of_le (smul_nonneg (weight_pos n).le (hT n).1)
    (term_le T hP hT n) hx
  rw [ContinuousLinearMap.smul_apply, smul_eq_zero] at h
  exact h.resolve_left (weight_pos n).ne'

theorem apply_eq_zero_iff (x : H) : average T x = 0 ↔ ∀ n, T n x = 0 := by
  refine ⟨apply_eq_zero T hP hT, fun hx => ?_⟩
  let ev := ContinuousLinearMap.apply ℂ H x
  have h := (summable T hP hT).hasSum.map ev ev.continuous
  change HasSum (fun n => weight n • T n x) (average T x) at h
  simp only [hx, smul_zero] at h
  exact h.unique hasSum_zero

end Microstates.OperatorAverage
