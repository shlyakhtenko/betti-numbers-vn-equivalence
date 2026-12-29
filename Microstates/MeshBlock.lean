import Microstates.BlockSplit
import Microstates.DyadicMesh

namespace Microstates.MeshBlock
open CStarAbsorption NormedSpace BlockSplit LocalSplit DyadicMesh SplitRefinement
noncomputable section
variable {A : Type} [CStarAlgebra A]

theorem segmentSum (P : ℝ → A) (t : ℝ) (n k i l : ℕ) :
    partialSum (chunk (inc P t n) k i) l =
      Complex.I • (P (mesh t n (i*k+l)) - P (mesh t n (i*k))) := by
  unfold partialSum chunk inc
  rw [← Finset.smul_sum]
  simpa only [Nat.add_zero,Nat.add_assoc] using congrArg (fun x : A => Complex.I • x)
    (Finset.sum_range_sub (fun j => P (mesh t n (i*k+j))) l)

theorem group (P : ℝ → A) (t : ℝ) (n k : ℕ) :
    coarseStep (inc P t n) k = fun i => exp (inc P (k*t) n i) := by
  funext i
  have eq (j : ℕ) : mesh t n (j*k) = mesh (k*t) n j := by
    rw [mesh,mesh,Nat.cast_mul]; ring
  rw [coarseStep,segmentSum,← Nat.succ_mul,eq,eq,inc]

theorem size (X : ℕ → A) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hx : ∀ i, ‖X i‖ ≤ r)
    (i j : ℕ) (hj : j < k) :
    ‖chunk X k i j‖ * ‖partialSum (chunk X k i) j‖ ≤ k * r^2 := by
  have h : ‖partialSum (chunk X k i) j‖ ≤ k*r := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun l _ => hx (i*k+l))).trans ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hr
  exact (mul_le_mul (hx _) h (norm_nonneg _) hr).trans_eq (by ring)

theorem scale (k n : ℕ) {t : ℝ} (ht : 0 < t) (C K : ℝ) :
    ((2^n : ℕ) : ℝ) * (cost k * (C * (2 * (k * (Real.sqrt (t/2^n) * K)^2))^2) * C) =
      cost k * (C * (2 * (k * (t * K^2)))^2 * C) * (1/2:ℝ)^n := by
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity),one_div,inv_pow]
  field_simp

end
end Microstates.MeshBlock
