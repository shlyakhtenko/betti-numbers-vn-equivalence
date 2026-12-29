import Microstates.BlockDecode
import Microstates.BlockColumn

namespace Microstates.BlockNorm
open MatrixTuple MatrixFlatten BlockColumn BlockDecode
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {M k n m : ℕ}

def slot (i : Fin k) : Fin M ↪ Fin (k*M) where
  toFun j := finProdFinEquiv (i,j)
  inj' := fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2

theorem coord (i : Fin k) (a : Fin k × Fin M) (j : Fin M) :
    col (slot i) (finProdFinEquiv a) j = if a = (i,j) then 1 else 0 := by
  simp [col,slot,Matrix.one_apply]

theorem assemble (x : Blocks k M) :
    flat x = ∑ i, ∑ j, col (slot i) * x i j * (col (slot j))ᴴ := by
  ext a b
  obtain ⟨⟨i,p⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨j,q⟩,rfl⟩ := finProdFinEquiv.surjective b
  simp only [entry,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,coord,
    Prod.mk.injEq,ite_and]
  simp [apply_ite (starRingEnd ℂ)]

theorem op [NeZero M] (x : Blocks k M) {R : ℝ} (h : ∀ i j, ‖x i j‖ ≤ R) :
    ‖flat x‖ ≤ k*(k*R) := by
  rw [assemble]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin k, ∑ _ : Fin k, R) ?_ (by simp)
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h₁ := Matrix.l2_opNorm_mul (col (slot i) * x i j) (col (slot j))ᴴ
  have h₂ := Matrix.l2_opNorm_mul (col (slot i)) (x i j)
  rw [Matrix.l2_opNorm_conjTranspose,column,mul_one] at h₁
  rw [column,one_mul] at h₂
  exact h₁.trans (h₂.trans (h i j))

theorem sym_norm (x : Mat M) : ‖sym x‖ ≤ ‖x‖ := by
  rw [sym,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  have h := norm_add_le x (star x)
  rw [norm_star] at h
  linarith

theorem bound [NeZero M] (a b : Fin n → Fin k → Fin k → Fin m) (y : Space m M)
    {R : ℝ} (h : ∀ i, ‖matrix y i‖ ≤ R) (l : Fin n) :
    ‖matrix (decode a b M y) l‖ ≤ k*(k*(R+R)) := by
  refine (sym_norm _).trans (op (raw a b y l) ?_)
  intro i j
  rw [raw,Matrix.of_apply]
  refine (norm_add_le _ _).trans (add_le_add (h _) ?_)
  rw [norm_smul,Complex.norm_I,one_mul]
  exact h _

end
end Microstates.BlockNorm
