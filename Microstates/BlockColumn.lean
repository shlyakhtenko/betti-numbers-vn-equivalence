import Microstates.MatrixSize

namespace Microstates.BlockColumn
open MatrixTuple MatrixSize HilbertSchmidt
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {N M : ℕ} (f : Fin N ↪ Fin M)

def col : Matrix (Fin M) (Fin N) ℂ := (1 : Mat M).submatrix id f

def block (a : Mat M) : Mat N := a.submatrix f f

theorem sandwich (a : Mat M) : (col f)ᴴ*a*col f = block f a := by
  ext i j
  simp [col,block,Matrix.mul_apply,Matrix.one_apply]

theorem one : block f 1 = 1 := Matrix.submatrix_one _ f.injective

theorem column [NeZero N] : ‖col f‖ = 1 := by
  have h := sandwich f 1
  rw [Matrix.mul_one,one] at h
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self (col f)
  rw [h,norm_one] at hh
  nlinarith [norm_nonneg (col f)]

theorem op [NeZero N] (a : Mat M) : ‖block f a‖ ≤ ‖a‖ := by
  rw [← sandwich]
  have h := Matrix.l2_opNorm_mul ((col f)ᴴ*a) (col f)
  have h' := Matrix.l2_opNorm_mul (col f)ᴴ a
  rw [column,mul_one] at h
  rw [Matrix.l2_opNorm_conjTranspose,column,one_mul] at h'
  exact h.trans h'

theorem sum (g : Fin M → ℝ) (h : ∀ i, 0 ≤ g i) :
    ∑ i, g (f i) ≤ ∑ i, g i := by
  rw [← Finset.sum_image (f := g) (g := f) f.injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => h i)

theorem bound (a : Mat M) : energy (block f a) ≤ energy a := by
  unfold energy
  refine le_trans ?_ (sum f (fun j => ∑ k, ‖a k j‖ ^ 2) (fun _ => by positivity))
  exact Finset.sum_le_sum fun i _ => sum f (fun k => ‖a k (f i)‖ ^ 2) (fun _ => sq_nonneg _)

theorem hs [NeZero N] (a : Mat M) {C : ℝ} (hc : 1 ≤ C) (hm : (M : ℝ) ≤ C*N) :
    size (block f a) ≤ C*size a := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hM : 0 < (M : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (NeZero.pos N) (by simpa using Fintype.card_le_of_injective f f.injective : N ≤ M)
  apply (sq_le_sq₀ (MatrixSize.nonneg _) (mul_nonneg (by linarith) (MatrixSize.nonneg _))).mp
  rw [mul_pow,MatrixSize.square,MatrixSize.square,← mul_div_assoc,div_le_div_iff₀ hN hM]
  have h' : (M : ℝ) ≤ C^2*N := hm.trans (mul_le_mul_of_nonneg_right (by nlinarith) hN.le)
  convert mul_le_mul (bound f a) h' hM.le (energy_nonneg a) using 1
  ring

end
end Microstates.BlockColumn
