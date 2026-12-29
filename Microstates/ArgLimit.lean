import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Microstates.StrongExp
import Microstates.ArgOperator

namespace Microstates.ArgLimit
open Filter NormedSpace CStarAbsorption ArgOperator
open scoped Topology Real
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
theorem pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
theorem small : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat


theorem cauchy (u : unitary (H →L[ℂ] H)) (x : H) : CauchySeq (fun n => cut (A := Op) u (radius n) ((1 + (u : Op)) x)) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  have ht : Tendsto (fun n => 2 * π * radius n * ‖x‖) atTop (𝓝 0) := by
    simpa using ((small.const_mul (2 * π)).mul_const ‖x‖)
  obtain ⟨N,h⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds he))
  refine ⟨N,fun n hn m hm => ?_⟩
  rw [dist_eq_norm]
  let T := (cut (A := Op) u (radius n) - cut (A := Op) u (radius m)) * (1 + (u : Op))
  refine (T.le_opNorm x).trans_lt ?_
  refine (mul_le_mul_of_nonneg_right (difference u (pos n) (pos m)) (norm_nonneg x)).trans_lt ?_
  rcases le_total (radius n) (radius m) with e|e
  · rw [max_eq_right e]; exact h m hm
  · rw [max_eq_left e]; exact h n hn

theorem exponential (u : unitary (H →L[ℂ] H)) (x : H) :
    Tendsto (fun n => exp (cut (A := Op) u (radius n)) ((1 + (u : Op)) x)) atTop (𝓝 ((u : Op) ((1 + (u : Op)) x))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun n => 2 * radius n * ‖x‖) atTop (𝓝 0) := by
    simpa using ((small.const_mul 2).mul_const ‖x‖)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  exact (((exp (cut (A := Op) u (radius n)) - (u : Op)) * (1 + (u : Op))).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (ArgOperator.error u (pos n)) (norm_nonneg x))

theorem exists_log (u : unitary (H →L[ℂ] H)) [Nontrivial H] (hd : DenseRange (1 + (u : Op) : Op)) :
    ∃ X : Op, star X = -X ∧ exp X = (u : Op) ∧
      ∀ x, Tendsto (fun n => cut (A := Op) u (radius n) x) atTop (𝓝 (X x)) := by
  let T := fun n => cut (A := Op) u (radius n)
  have hb : ∀ n, ‖T n‖ ≤ π := fun n => bound u (pos n)
  obtain ⟨X,_,h⟩ := boundedOperators_exists_strong_limit _ hd T π Real.pi_pos.le hb (cauchy u)
  refine ⟨X,?_,?_,h⟩
  · symm
    apply strongOperator_star_limit atTop T X (-X) h
    intro x
    simp only [T,skew,ContinuousLinearMap.neg_apply]
    exact (h x).neg
  · apply DFunLike.coe_injective
    apply hd.equalizer (exp X).continuous (u : Op).continuous
    funext x
    exact tendsto_nhds_unique (StrongExp.limit T X π hb h ((1 + (u : Op)) x)) (exponential u x)

end
end Microstates.ArgLimit
