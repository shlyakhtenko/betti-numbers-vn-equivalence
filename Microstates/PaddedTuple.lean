import Microstates.PaddedMatrix
import Microstates.MicrostateProfile

namespace Microstates.PaddedTuple
open PaddedMatrix MatrixTuple Matrix MicrostateProfile BlockColumn
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n N K : ℕ} (m : ℕ)

def join (x : Space n N) (y : Space n K) : Space n (N+K*m) :=
  ofMatrices (fun i => pad m (matrix x i) (matrix y i)) (by
    intro i
    change star (pad m (matrix x i) (matrix y i)) = _
    rw [← adj,Matrix.star_eq_conjTranspose,Matrix.star_eq_conjTranspose,(hermitian x i).eq,
      (hermitian y i).eq])

def first (N K m : ℕ) : Fin N ↪ Fin (N+K*m) :=
  ⟨fun i => idx N K m (Sum.inl i), fun _ _ h => Sum.inl.inj ((idx N K m).injective h)⟩

theorem extends_block (x : Space n N) (y : Space n K) :
    BlockRecovery.Extends (first N K m) x (join m x y) := by
  intro i
  ext j k
  obtain ⟨j,rfl⟩ := (idx N K m).surjective j
  change (pad m (matrix x i) (matrix y i) * col (first N K m)) _ _ = _
  have h (a : Fin (N+K*m)) (b : Fin N) :
      col (first N K m) a b = if a = idx N K m (Sum.inl b) then 1 else 0 := by simp [BlockColumn.col,first,Matrix.one_apply]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [h,mul_ite,ite_mul,mul_one,one_mul,mul_zero,zero_mul,
    Finset.sum_ite_eq',Equiv.apply_eq_iff_eq,Finset.mem_univ,if_true]
  cases j <;> simp [pad,raw]

theorem words (x : Space n N) (y : Space n K) (w : List (Fin n)) :
    word (matrix (join m x y)) w = pad m (word (matrix x) w) (word (matrix y) w) := by
  induction w with
  | nil => exact (PaddedMatrix.one m).symm
  | cons i w ih =>
    rw [word_cons,word_cons,word_cons,ih,PaddedMatrix.mul]
    rfl

theorem trace_pad (x : Mat N) (y : Mat K) :
    Matrix.trace (pad m x y) = Matrix.trace x + m * Matrix.trace y := by
  have ht : Matrix.trace (pad m x y) = Matrix.trace (raw m x y) :=
    (idx N K m).symm.sum_comp (fun i => raw m x y i i)
  rw [ht]
  have e : Matrix.trace (raw m x y) = Matrix.trace x +
      Matrix.trace (Matrix.blockDiagonal (fun _ : Fin m => y)) := by
    simp [Matrix.trace,raw,Fintype.sum_sum_type]
  rw [e,Matrix.trace_blockDiagonal]
  simp

theorem formula (x : Space n N) (y : Space n K) (w : List (Fin n)) (hn : 0 < N) (hk : 0 < K) :
    tr (word (matrix (join m x y)) w) =
      ((N : ℝ) / (N+K*(m : ℝ))) • tr (word (matrix x) w) +
      (1 - (N : ℝ) / (N+K*(m : ℝ))) • tr (word (matrix y) w) := by
  rw [words,tr,tr,tr,trace_pad]
  simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_mul,Nat.cast_add,Nat.cast_mul]
  have hd : (N : ℂ)+K*(m : ℂ) ≠ 0 := by exact_mod_cast (show N+K*m ≠ 0 by omega)
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (K : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [one_sub_div hd,add_sub_cancel_left]
  field_simp [hn',hk']

end
end Microstates.PaddedTuple
