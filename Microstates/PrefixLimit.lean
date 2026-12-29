import Microstates.DyadicTrace

namespace Microstates.PrefixLimit
open CStarAbsorption Filter
open scoped ComplexOrder Topology
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem transfer (x y : ℕ → A) (z : A) (C : ℝ)
    (hx : ∀ n, x n ∈ unitary A) (hy : ∀ n, y n ∈ unitary A)
    (h : ∀ n, ‖τ.positiveMap (x n * star (y n)) - 1‖ ≤ C * (1/2:ℝ)^n)
    (hz : Tendsto (fun n => J (y n)) atTop (𝓝 (J z))) :
    Tendsto (fun n => J (x n)) atTop (𝓝 (J z)) := by
  have hd : Tendsto (fun n => dist (J (x n)) (J (y n))) atTop (𝓝 0) := by
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul C).const_mul 2
    have hs := ht.sqrt
    simp only [mul_zero,Real.sqrt_zero] at hs
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hs
    rw [dist_comm]
    exact (Real.sqrt_sq dist_nonneg).symm.trans_le
      (Real.sqrt_le_sqrt ((DyadicTrace.gap τ (hx n) (hy n)).trans
        (mul_le_mul_of_nonneg_left (h n) (by norm_num))))
  have hs := hd.add (tendsto_iff_dist_tendsto_zero.mp hz)
  rw [zero_add] at hs
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (J (y n)) _) hs)

end
end Microstates.PrefixLimit
