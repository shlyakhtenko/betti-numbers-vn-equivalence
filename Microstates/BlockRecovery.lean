import Microstates.PolarControl
import Microstates.BlockColumn
import Microstates.OrbitAction

namespace Microstates.BlockRecovery
open MatrixTuple MatrixSize BlockColumn OrbitAction
open scoped Matrix Matrix.Norms.L2Operator
variable {n N M : ℕ} (f : Fin N ↪ Fin M)

def Extends (x : Space n N) (X : Space n M) : Prop :=
  ∀ i, matrix X i * col f = col f * matrix x i

theorem intertwine {x y : Space n N} {X Y : Space n M} (hx : Extends f x X)
    (hy : Extends f y Y) (w : Mat M) (i : Fin n) :
    block f w * matrix x i - matrix y i * block f w =
      block f (w * matrix X i - matrix Y i * w) := by
  have h := congrArg Matrix.conjTranspose (hy i)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,(hermitian Y i).eq,(hermitian y i).eq] at h
  rw [← sandwich,← sandwich,Matrix.mul_sub,Matrix.sub_mul]
  simp only [Matrix.mul_assoc,hx i]
  rw [← Matrix.mul_assoc (col f)ᴴ (matrix Y i),h,Matrix.mul_assoc]

theorem small [NeZero N] (w : Mat M) (hw : ‖w-1‖ ≤ 1/4) :
    ‖block f w-1‖ ≤ 1/4 := by
  have he : block f (w-1) = block f w - 1 := by
    rw [← one f]
    rfl
  rw [← he]
  exact (op f _).trans hw

theorem recover [NeZero N] {C : ℝ} (hc : 1 ≤ C) (hm : (M : ℝ) ≤ C*N)
    {x y : Space n N} {X Y : Space n M} (hx : Extends f x X) (hy : Extends f y Y)
    (w : unitary (Mat M)) (hw : ‖w.val-1‖ ≤ 1/4) :
    ∃ u : unitary (Mat N), dist x (act u y) ≤ n*(4*C)*dist (act w X) Y := by
  obtain ⟨u,hu⟩ := PolarControl.replace _ (small f w.val hw)
  refine ⟨star u,?_⟩
  rw [dist_eq_norm,dist_eq_norm,mul_assoc]
  refine (OrbitDecoder.coord_sum _).trans ?_
  refine le_trans (b := ∑ _ : Fin n, 4*C*‖act w X - Y‖) ?_ (by simp [mul_assoc])
  apply Finset.sum_le_sum
  intro i _
  have h := hu (matrix x i) (matrix y i) (hermitian x i).eq (hermitian y i).eq
  rw [intertwine f hx hy] at h
  have he : w.val * matrix X i - matrix Y i * w.val = matrix (act w X - Y) i * w.val := by
    rw [matrix_sub,action,sub_mul,mul_assoc,w.property.1,mul_one]
  rw [he] at h
  rw [matrix_sub,action,show (star u).val = star u.val from rfl,star_star]
  refine h.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (BlockColumn.hs f _ hc hm).trans ?_
  rw [RelativeUnitary.isometry_right]
  exact mul_le_mul_of_nonneg_left (coord _ _) (by linarith)

end Microstates.BlockRecovery
