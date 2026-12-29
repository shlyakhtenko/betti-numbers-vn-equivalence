import Microstates.RelativeUnitary
import Microstates.OrbitRate

namespace Microstates.OrbitWord
open MatrixTuple MatrixSize MicrostateProfile
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m N : ℕ}

abbrev Poly (m : ℕ) := List (ℂ × List (Fin m))

def eval {A : Type*} [Ring A] [Algebra ℂ A] (x : Fin m → A) (p : Poly m) :=
  (p.map fun t => t.1 • word x t.2).sum

theorem cons {A : Type*} [Ring A] [Algebra ℂ A] (x : Fin m → A)
    (t : ℂ × List (Fin m)) (p : Poly m) :
    eval x (t :: p) = t.1 • word x t.2 + eval x p := rfl

def lip (R : ℝ) : List (Fin m) → ℝ
  | [] => 0
  | _ :: w => R * lip R w + R ^ w.length

theorem word_lip {R : ℝ} (hr : 0 ≤ R) {x y : Space m N}
    (hx : ∀ i, ‖matrix x i‖ ≤ R) (hy : ∀ i, ‖matrix y i‖ ≤ R) (w : List (Fin m)) :
    size (word (matrix x) w - word (matrix y) w) ≤ lip R w * dist x y := by
  induction w with
  | nil =>
    rw [word_nil,word_nil,sub_self,lip,zero_mul]
    exact (le_op _).trans_eq norm_zero
  | cons i w ih =>
    rw [word_cons,word_cons,lip,add_mul,mul_assoc,
      show matrix x i * word (matrix x) w - matrix y i * word (matrix y) w =
        matrix x i * (word (matrix x) w - word (matrix y) w) +
        (matrix x i - matrix y i) * word (matrix y) w by noncomm_ring]
    refine (MatrixSize.add _ _).trans (add_le_add ?_ ?_)
    · exact (left _ _).trans (mul_le_mul (hx i) ih (nonneg _) hr)
    · refine (right _ _).trans (mul_le_mul (HilbertSchmidt.word_bound hr hy w) ?_
        (nonneg _) (pow_nonneg hr _))
      rw [← matrix_sub,dist_eq_norm]
      exact coord _ _

theorem lipschitz {R : ℝ} (hr : 0 ≤ R) (p : Poly m) :
    ∃ C ≥ (0:ℝ), ∀ {N : ℕ} (x y : Space m N), (∀ i, ‖matrix x i‖ ≤ R) →
      (∀ i, ‖matrix y i‖ ≤ R) →
      size (eval (matrix x) p - eval (matrix y) p) ≤ C * dist x y := by
  induction p with
  | nil =>
    refine ⟨0,le_rfl,fun x y _ _ => ?_⟩
    simp only [eval,List.map_nil,List.sum_nil,sub_self,zero_mul]
    exact (le_op _).trans_eq norm_zero
  | cons t p ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨‖t.1‖ * |lip R t.2| + C,by positivity,fun x y hx hy => ?_⟩
    rw [cons,cons,add_sub_add_comm,← smul_sub,add_mul,mul_assoc]
    refine (MatrixSize.add _ _).trans (add_le_add ?_ (h x y hx hy))
    rw [MatrixSize.smul]
    exact mul_le_mul_of_nonneg_left ((word_lip hr hx hy _).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg)) (norm_nonneg _)

theorem equivariant {x y : Space m N} (u : unitary (Mat N))
    (h : ∀ i, matrix y i = (u : Mat N) * matrix x i * star (u : Mat N)) (p : Poly m) :
    eval (matrix y) p = (u : Mat N) * eval (matrix x) p * star (u : Mat N) := by
  have hw (w : List (Fin m)) : word (matrix y) w =
      (u : Mat N) * word (matrix x) w * star (u : Mat N) := by
    induction w with
    | nil => rw [word_nil,word_nil,mul_one,u.property.2]
    | cons i w ih =>
      rw [word_cons,h,ih,word_cons,← mul_assoc,← mul_assoc,
        mul_assoc _ (star (u : Mat N)) (u : Mat N),u.property.1,mul_one]
      simp only [mul_assoc]
  induction p with
  | nil => simp [eval]
  | cons t p ih =>
    rw [cons,cons,hw,ih,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]

end
end Microstates.OrbitWord
