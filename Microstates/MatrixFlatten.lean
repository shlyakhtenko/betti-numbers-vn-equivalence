import Microstates.MatrixSize
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace Microstates.MatrixFlatten
open MatrixTuple MatrixSize
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {k M : ℕ}

abbrev Blocks (k M : ℕ) := Matrix (Fin k) (Fin k) (Mat M)

def flat : Blocks k M ≃ₐ[ℂ] Mat (k*M) :=
  (Matrix.compAlgEquiv (Fin k) (Fin M) ℂ ℂ).trans (Matrix.reindexAlgEquiv _ _ finProdFinEquiv)

theorem entry (x : Blocks k M) (i j : Fin k × Fin M) :
    flat x (finProdFinEquiv i) (finProdFinEquiv j) = x i.1 j.1 i.2 j.2 := by
  change x (finProdFinEquiv.symm (finProdFinEquiv i)).1
    (finProdFinEquiv.symm (finProdFinEquiv j)).1
    (finProdFinEquiv.symm (finProdFinEquiv i)).2 (finProdFinEquiv.symm (finProdFinEquiv j)).2 = _
  simp

theorem adj (x : Blocks k M) : flat (star x) = star (flat x) := by
  ext i j
  obtain ⟨a,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨b,rfl⟩ := finProdFinEquiv.surjective j
  simp only [entry,Matrix.star_apply]

theorem trace (x : Blocks k M) :
    tr (flat x) = (∑ i, tr (x i i)) / k := by
  unfold tr Matrix.trace
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simp only [Matrix.diag_apply,entry,Nat.cast_mul,← Finset.sum_div,div_div,mul_comm]

theorem square (x : Blocks k M) :
    size (flat x)^2 = (∑ i, ∑ j, size (x i j)^2) / k := by
  have h (N : ℕ) (a : Mat N) : size a ^ 2 = (tr (star a * a)).re := by
    rw [MatrixSize.square,Matrix.star_eq_conjTranspose,tr_star_mul]
    rfl
  rw [h,← adj,← map_mul,trace]
  simp only [Matrix.mul_apply,Matrix.star_apply,tr,Matrix.trace_sum,Finset.sum_div,
    Complex.div_natCast_re,Complex.re_sum,h]
  rw [Finset.sum_comm]

theorem bound (x : Blocks k M) {r : ℝ} (hr : 0 ≤ r) (hx : ∀ i j, size (x i j) ≤ r) :
    size (flat x) ≤ k*r := by
  apply (sq_le_sq₀ (MatrixSize.nonneg _) (by positivity)).mp
  rw [square]
  rcases Nat.eq_zero_or_pos k with h0|hk
  · simp [h0]
  refine (div_le_self (by positivity) ?_).trans ?_
  · exact_mod_cast Nat.succ_le_of_lt (by omega : 0 < k)
  · have hh := Finset.sum_le_sum (s := Finset.univ) fun i =>
      fun _ => Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        pow_le_pow_left₀ (MatrixSize.nonneg _) (hx i j) 2
    simpa [mul_pow, pow_two,mul_assoc,mul_left_comm,mul_comm] using hh

def diag (k : ℕ) (u : Mat M) : Blocks k M := Matrix.diagonal (fun _ => u)

theorem left (u : Mat M) (x : Blocks k M) (i j : Fin k) :
    (diag k u * x) i j = u * x i j := by simp [diag]

theorem right (u : Mat M) (x : Blocks k M) (i j : Fin k) :
    (x * diag k u) i j = x i j * u := by simp [diag]

theorem star_diag (k : ℕ) (u : Mat M) : star (diag k u) = diag k (star u) := by
  ext i j : 1
  simp [diag,Matrix.star_apply,Matrix.diagonal_apply,eq_comm]
  split <;> simp

theorem diag_mul (k : ℕ) (u v : Mat M) : diag k u * diag k v = diag k (u*v) := by
  ext i j : 1
  rw [left]
  simp [diag,Matrix.diagonal_apply]

def lift (k : ℕ) (u : unitary (Mat M)) : unitary (Mat (k*M)) := by
  refine ⟨flat (diag k u.val),?_,?_⟩
  · rw [← adj,← map_mul,star_diag,diag_mul,u.property.1]
    exact map_one flat
  · rw [← adj,← map_mul,star_diag,diag_mul,u.property.2]
    exact map_one flat

theorem rotate (u : unitary (Mat M)) (x : Blocks k M) :
    (lift k u).val * flat x * star (lift k u).val =
      flat (Matrix.of fun i j => u.val * x i j * star u.val) := by
  change flat (diag k u.val) * flat x * star (flat (diag k u.val)) = _
  rw [← adj,← map_mul,← map_mul,star_diag]
  congr 1
  ext i j : 1
  rw [right,left]
  rfl

end
end Microstates.MatrixFlatten
