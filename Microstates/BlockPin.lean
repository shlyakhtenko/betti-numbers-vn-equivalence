import Microstates.BlockRepair

namespace Microstates.BlockPin
open MatrixTuple MatrixSize BlockColumn OrbitAction BlockRepair
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {N M n : ℕ} (f : Fin N ↪ Fin M)

def pin (x : Mat N) : Mat M := col f * x * (col f)ᴴ

theorem iso : (col f)ᴴ * col f = 1 := by
  have h := sandwich f 1
  rwa [Matrix.mul_one,BlockColumn.one] at h

theorem action (x : Mat N) : pin f x * col f = col f * x := by
  rw [pin,Matrix.mul_assoc,iso,Matrix.mul_one]

theorem product (x y : Mat N) : pin f x * pin f y = pin f (x*y) := by
  unfold pin
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (col f * x),iso,Matrix.mul_one,
    Matrix.mul_assoc (col f) x]

theorem adj (x : Mat N) : star (pin f x) = pin f (star x) := by
  simp only [pin,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem op [NeZero N] (x : Mat N) : ‖pin f x‖ ≤ ‖x‖ := by
  have h := Matrix.l2_opNorm_mul (col f * x) (col f)ᴴ
  have h' := Matrix.l2_opNorm_mul (col f) x
  rw [Matrix.l2_opNorm_conjTranspose,column,mul_one] at h
  rw [column,one_mul] at h'
  exact h.trans h'

theorem projection : IsStarProjection (pin f 1) :=
  ⟨by rw [IsIdempotentElem,product,one_mul],by rw [IsSelfAdjoint,adj,star_one]⟩

theorem patch_col (x : Mat N) (y : Mat M) :
    patch (pin f 1) (pin f x) y * col f = col f * x := by
  rw [patch,Matrix.add_mul,action,Matrix.mul_assoc _ (1-pin f 1),Matrix.sub_mul _ _ (col f),
    Matrix.one_mul,action,Matrix.mul_one,sub_self,Matrix.mul_zero,add_zero]

theorem recovery [NeZero N] [NeZero M] (x : Space n N) (y : Space n M)
    (z : Mat M) (hz : z * pin f 1 = z) {d : ℝ}
    (hd : (∑ i, 3*(size (matrix y i*z - z*pin f (matrix x i)) +
      (‖matrix y i‖+‖matrix x i‖)*size (star z*z-pin f 1))) < d) :
    OrbitCover.Near f d x y := by
  obtain ⟨u,hu⟩ := ColumnRepair.repair (projection f) z hz
  let a := act (star u) y
  let X : Space n M := ofMatrices
    (fun i => patch (pin f 1) (pin f (matrix x i)) (matrix a i)) (by
      intro i
      exact herm (projection f) _ _ (by rw [adj]; exact congrArg _ (hermitian x i).eq)
        (hermitian a i).eq)
  refine ⟨X,fun i => patch_col f _ _,star u,?_⟩
  change dist X a < d
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hd
  refine (OrbitDecoder.coord_sum _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hs : pin f 1 * pin f (matrix x i) = pin f (matrix x i) := by rw [product,one_mul]
  rw [matrix_sub]
  refine (bound (projection f) _ (matrix a i) (by rw [adj]; exact congrArg _ (hermitian x i).eq)
    (hermitian a i).eq hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he : matrix a i = star u.val * matrix y i * u.val := by
    rw [show a = act (star u) y from rfl,OrbitAction.action,show (star u).val = star u.val from rfl,star_star]
  rw [he]
  refine (move u z _ _ hs).trans (add_le_add_right ?_ _)
  exact mul_le_mul (add_le_add_right (op f _) _) hu (MatrixSize.nonneg _) (by positivity)

end
end Microstates.BlockPin
