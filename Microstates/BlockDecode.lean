import Microstates.MatrixFlatten
import Microstates.CornerSequence

namespace Microstates.BlockDecode
open MatrixTuple MatrixSize OrbitAction MatrixFlatten
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {m n k M : ℕ} (a b : Fin n → Fin k → Fin k → Fin m)

def raw (y : Space m M) (l : Fin n) : Blocks k M :=
  Matrix.of fun i j => matrix y (a l i j) + Complex.I • matrix y (b l i j)

def sym (x : Mat M) := (1/2 : ℂ) • (x + star x)

theorem herm (x : Mat M) : (sym x).IsHermitian := by
  change star (sym x) = sym x
  simp [sym,star_smul,add_comm]

def decode (M : ℕ) (y : Space m M) : Space n (k*M) :=
  ofMatrices (fun l => sym (flat (raw a b y l))) (fun _ => herm _)

theorem sym_dist (x y : Mat M) : size (sym x - sym y) ≤ size (x-y) := by
  rw [sym,sym,← smul_sub,show x + star x - (y + star y) = (x-y)+star (x-y) by
    rw [star_sub]; abel,MatrixSize.smul]
  refine (mul_le_mul_of_nonneg_left (MatrixSize.add _ _) (norm_nonneg _)).trans ?_
  rw [adjoint,norm_div,norm_one,Complex.norm_ofNat]
  linarith

theorem raw_dist (x y : Space m M) (l : Fin n) :
    size (flat (raw a b x l) - flat (raw a b y l)) ≤ k*(2*dist x y) := by
  rw [← map_sub]
  refine MatrixFlatten.bound _ (by positivity) ?_
  intro i j
  simp only [Matrix.sub_apply,raw,Matrix.of_apply,add_sub_add_comm,← smul_sub,
    ← matrix_sub,dist_eq_norm]
  refine (MatrixSize.add _ _).trans ?_
  rw [MatrixSize.smul,Complex.norm_I,one_mul,two_mul]
  exact add_le_add (coord _ _) (coord _ _)

theorem lipschitz (x y : Space m M) :
    dist (decode a b M x) (decode a b M y) ≤ n*(k*(2*dist x y)) := by
  rw [dist_eq_norm]
  refine (OrbitDecoder.coord_sum _).trans ?_
  refine le_trans (b := ∑ _ : Fin n, (k:ℝ)*(2*dist x y)) ?_ (by simp)
  exact Finset.sum_le_sum fun i _ => by
    rw [matrix_sub]
    exact (sym_dist _ _).trans (raw_dist a b x y i)

theorem equivariant (u : unitary (Mat M)) (x : Space m M) :
    decode a b M (act u x) = act (lift k u) (decode a b M x) := by
  have h (l : Fin n) : flat (raw a b (act u x) l) =
      (lift k u).val * flat (raw a b x l) * star (lift k u).val := by
    rw [rotate]
    congr 1
    ext i j : 1
    simp only [raw,Matrix.of_apply,action,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  apply MatrixTuple.ext
  intro l
  simp only [decode,matrix_ofMatrices,action,h,sym,mul_smul_comm,smul_mul_assoc,
    star_mul,star_star,mul_add,add_mul,mul_assoc]

theorem continuous : CornerSequence.ContinuousOrbit (decode a b) := by
  intro d hd
  refine ⟨d / ((n:ℝ)*k*2+1),by positivity,fun M y z u hu => ⟨lift k u,?_⟩⟩
  rw [← equivariant]
  refine (lipschitz a b y _).trans_lt ?_
  rw [lt_div_iff₀ (by positivity)] at hu
  linarith [dist_nonneg (x := y) (y := act u z)]

end
end Microstates.BlockDecode
