import Microstates.MatrixCut
import Mathlib.Analysis.Matrix.Spectrum

namespace Microstates.RoundSpectrum
open MatrixTuple MatrixSize HilbertSchmidt MatrixCut BlockColumn
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {M N : ℕ}

theorem scalar (x : ℝ) :
    ‖(if 1/2 < x then (1:ℂ) else 0) - x‖ ≤ 2 * ‖(x:ℂ)*x-x‖ := by
  rw [show (x:ℂ)*x-x = (1-x)*(-x) by ring,norm_mul,norm_neg,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real]
  split_ifs with h
  · rw [← Complex.ofReal_sub,Complex.norm_real]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (1-x), le_abs_self x]
  · rw [zero_sub,norm_neg,Complex.norm_real]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg x,le_abs_self (1-x)]

theorem diagonal_size (a : Fin M → ℂ) :
    size (Matrix.diagonal a) ^ 2 = (∑ i, ‖a i‖ ^ 2) / M := by
  simp [MatrixSize.square,energy,Matrix.diagonal_apply,apply_ite (‖·‖),ite_pow]

theorem diagonal_bound (a : Fin M → ℝ) :
    let d := Matrix.diagonal (fun i => (a i : ℂ))
    size (Matrix.diagonal (fun i => if 1/2 < a i then (1:ℂ) else 0) - d) ≤
      2 * size (d*d-d) := by
  intro d
  apply (sq_le_sq₀ (MatrixSize.nonneg _) (mul_nonneg (by norm_num) (MatrixSize.nonneg _))).mp
  unfold d
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_sub,Matrix.diagonal_sub,
    mul_pow,diagonal_size,diagonal_size,← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (scalar (a i)) 2

open Classical in
theorem indicator (f : Fin N ↪ Fin M) :
    col f * (col f)ᴴ = Matrix.diagonal (fun i => if i ∈ Set.range f then (1:ℂ) else 0) := by
  classical
  ext i j
  by_cases hi : i ∈ Set.range f
  · obtain ⟨k,rfl⟩ := hi
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp [col,Matrix.one_apply,Matrix.diagonal_apply,eq_comm]
    · intro l _ hl
      simp [col,Matrix.one_apply,f.injective.eq_iff, Ne.symm hl]
  · have h (k) : i ≠ f k := fun e => hi ⟨k,e.symm⟩
    simp [Matrix.mul_apply,col,Matrix.one_apply,Matrix.diagonal_apply,h]
    exact fun _ k => (h k).symm

theorem rotate (u : unitary (Mat M)) (f : Fin N ↪ Fin M) :
    ∃ c : Cut M N, proj c = Unitary.conjStarAlgAut ℂ _ u (col f * (col f)ᴴ) := by
  have hf := sandwich f 1
  rw [Matrix.mul_one, BlockColumn.one] at hf
  have hu : (u : Mat M)ᴴ * (u : Mat M) = 1 := u.property.1
  refine ⟨⟨(u : Mat M) * col f, ?_⟩, ?_⟩
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (u : Mat M)ᴴ,
      hu,Matrix.one_mul,hf]
  · simp only [proj,Matrix.conjTranspose_mul,Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose,Matrix.mul_assoc]

theorem rounding {A : Mat M} (ha : A.IsHermitian) :
    ∃ N, ∃ c : Cut M N, size (proj c - A) ≤ 2 * size (A*A-A) := by
  classical
  let s := Finset.univ.filter fun i => 1/2 < ha.eigenvalues i
  let f := (s.orderEmbOfFin rfl).toEmbedding
  obtain ⟨c,hc⟩ := rotate ha.eigenvectorUnitary f
  have hr : Set.range f = ↑s := s.range_orderEmbOfFin rfl
  refine ⟨s.card,c,?_⟩
  rw [hc,indicator]
  simp only [hr,Finset.mem_coe,s,Finset.mem_filter,Finset.mem_univ,true_and]
  conv_lhs => arg 1; arg 2; rw [ha.spectral_theorem]
  rw [← map_sub]
  conv_rhs => rw [ha.spectral_theorem,← map_mul,← map_sub]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, RelativeUnitary.isometry_right,
    RelativeUnitary.isometry]
  exact diagonal_bound ha.eigenvalues

end
end Microstates.RoundSpectrum
