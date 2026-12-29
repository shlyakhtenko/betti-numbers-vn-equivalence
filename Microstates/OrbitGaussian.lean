import Microstates.GUENorm

namespace Microstates.OrbitGaussian
open Filter MeasureTheory MatrixTuple GUE PackingReduction Real
open scoped GaussianPacking Matrix.Norms.L2Operator
noncomputable section

abbrev H (N : ℕ) := first sampleMatrix 1 N

def good (N : ℕ) := {ω | ‖matrix (H N ω) 0‖ ≤ 16}

theorem mass {N : ℕ} (hn : 0 < N) : 1/2 ≤ (law N).real (good N) := by
  have he : (law N).real ((good N)ᶜ) ≤ 1/2 := by
    refine (GUENorm.tail hn (0 : Fin 1)).trans ?_
    have hl : 1 ≤ (N : ℝ) := by exact_mod_cast hn
    rw [show -16 * (N : ℝ) = -(16*N) by ring,exp_neg,one_div]
    exact (inv_le_inv₀ (exp_pos _) (by norm_num : (0 : ℝ) < 2)).mpr
      (by linarith [add_one_le_exp (16*(N:ℝ))])
  have hu := measureReal_union_le (μ := law N) (good N) (good N)ᶜ
  rw [Set.union_compl_self,probReal_univ] at hu
  linarith

theorem ball {N : ℕ} (hn : 0 < N) {r : ℝ} (hr : 0 < r) (z : Space 1 N) :
    (law N).real {ω | dist (H N ω) z ≤ r} ≤ (√(exp 1) * r) ^ (N^2) := by
  let e := stdOrthonormalBasis ℝ (Space 1 N)
  have hc : 1 * (N : ℝ)^2 ≤ (Fintype.card (Fin (Module.finrank ℝ (Space 1 N))) : ℝ) := by
    simp [MatrixTuple.finrank]
  have h := SmallBall.small_ball_of_law (Q := ContinuousLinearMap.id ℝ (Space 1 N))
    (σ := fun _ => 1) (law_first 1 N) hn one_pos one_pos hr hc
    e.orthonormal e.orthonormal (fun _ => le_rfl) (fun _ _ => by simp) z
  simpa [H,dist_eq_norm,← Nat.cast_pow] using h

end
end Microstates.OrbitGaussian
