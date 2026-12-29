import CStarAbsorption.StrongOperatorProducts
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace Microstates.StrongExp
open CStarAbsorption Filter NormedSpace
open scoped Topology Nat
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

theorem powers (T : ℕ → Op) (S : Op) (M : ℝ) (hb : ∀ n, ‖T n‖ ≤ M)
    (ht : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (S x))) (k : ℕ) (x : H) :
    Tendsto (fun n => (T n ^ k) x) atTop (𝓝 ((S ^ k) x)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ']
    exact strongOperator_mul_tendsto atTop T (fun n => T n ^ k) S (S ^ k) M hb ht ih x

theorem series (X : Op) (x : H) :
    exp X x = ∑' k : ℕ, (k !⁻¹ : ℂ) • (X ^ k) x := by
  let f := ContinuousLinearMap.apply ℂ H x
  exact ((exp_series_hasSum_exp' (𝕂 := ℂ) X).map f f.continuous).tsum_eq.symm

theorem limit [Nontrivial H] (T : ℕ → Op) (S : Op) (M : ℝ) (hb : ∀ n, ‖T n‖ ≤ M)
    (ht : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (S x))) (x : H) :
    Tendsto (fun n => exp (T n) x) atTop (𝓝 (exp S x)) := by
  simp only [series]
  refine tendsto_tsum_of_dominated_convergence
    ((norm_expSeries_summable' (𝕂 := ℂ) (M : ℂ)).mul_right ‖x‖)
    (fun k => (powers T S M hb ht k x).const_smul _) (Eventually.of_forall ?_)
  intro n k
  rw [norm_smul,norm_smul,norm_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply ((T n ^ k).le_opNorm x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _)
    ((hb n).trans (by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _)) _)

end
end Microstates.StrongExp
