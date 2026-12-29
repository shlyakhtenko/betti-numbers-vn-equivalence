import Microstates.BlockColumn
import Microstates.RelativeUnitary
import Microstates.MicrostateProfile

namespace Microstates.MatrixCut
open MatrixTuple MicrostateProfile BlockColumn
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {M N n : ℕ}

structure Cut (M N : ℕ) where
  V : Matrix (Fin M) (Fin N) ℂ
  iso : Vᴴ * V = 1

variable (c : Cut M N)

def proj := c.V * c.Vᴴ

def compress (a : Mat M) : Mat N := c.Vᴴ * a * c.V

theorem proj_norm : ‖proj c‖ ≤ 1 := by
  have h : IsStarProjection (proj c) := by
    constructor
    · show proj c * proj c = proj c
      unfold proj
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc c.Vᴴ,c.iso,Matrix.one_mul]
    · show star (proj c) = _
      simp [proj, Matrix.star_eq_conjTranspose]
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self (proj c)
  rw [← Matrix.star_eq_conjTranspose,h.2,h.1] at hh
  nlinarith

theorem op [NeZero N] (a : Mat M) : ‖compress c a‖ ≤ ‖a‖ := by
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self c.V
  rw [c.iso,norm_one] at hh
  have hv : ‖c.V‖ = 1 := by nlinarith [norm_nonneg c.V]
  have h := Matrix.l2_opNorm_mul (c.Vᴴ*a) c.V
  have h' := Matrix.l2_opNorm_mul c.Vᴴ a
  rw [hv,mul_one] at h
  rw [Matrix.l2_opNorm_conjTranspose,hv,one_mul] at h'
  exact h.trans h'

theorem weight : tr (proj c) = (N : ℂ)/M := by
  simp [tr,proj,Matrix.trace_mul_comm c.V,c.iso]

theorem lift_word (x : Fin n → Mat M) (w : List (Fin n)) :
    c.V * word (fun i => compress c (x i)) w * c.Vᴴ =
      word (fun i => proj c * x i) w * proj c := by
  induction w with
  | nil => simp [word,proj]
  | cons i w ih =>
    simp only [word,List.map_cons,List.prod_cons] at ih ⊢
    rw [Matrix.mul_assoc (proj c * x i), ← ih]
    simp only [proj,compress,Matrix.mul_assoc]

theorem moments [NeZero M] [NeZero N] (x : Fin n → Mat M) (w : List (Fin n)) :
    tr (word (fun i => compress c (x i)) w) =
      tr (word (fun i => proj c * x i) w * proj c) / tr (proj c) := by
  rw [← lift_word,weight,tr,tr,Matrix.trace_mul_comm _ c.Vᴴ,
    ← Matrix.mul_assoc,c.iso,Matrix.one_mul]
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  field_simp

theorem trace_le (a : Mat M) : ‖tr a‖ ≤ MatrixSize.size a := by
  by_cases hm : M = 0
  · subst M
    simpa [tr] using MatrixSize.nonneg a
  have hp : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin M => (1 : ℝ))
    (fun i => ‖a i i‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h
  have he : ∑ i, ‖a i i‖ ^ 2 ≤ HilbertSchmidt.energy a :=
    Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => ‖a j i‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [tr,norm_div,Complex.norm_natCast,Matrix.trace]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) hp.le).trans ?_
  apply (sq_le_sq₀ (by positivity) (MatrixSize.nonneg _)).mp
  rw [div_pow,MatrixSize.square,div_le_div_iff₀ (by positivity) hp]
  change (∑ i, ‖a i i‖)^2 * M ≤ _
  convert mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left he hp.le)) hp.le using 1
  ring

end
end Microstates.MatrixCut
