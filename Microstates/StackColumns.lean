import Microstates.MatrixFlatten

namespace Microstates.StackColumns
open MatrixTuple MatrixFlatten
open scoped Matrix
noncomputable section
variable {n N L : ℕ}

def stack (w : Fin n → Matrix (Fin L) (Fin N) ℂ) :
    Matrix (Fin (n*L)) (Fin N) ℂ :=
  Matrix.of fun i j => w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 j

theorem entry (w : Fin n → Matrix (Fin L) (Fin N) ℂ) (i : Fin n × Fin L) (j : Fin N) :
    stack w (finProdFinEquiv i) j = w i.1 i.2 j := by simp only [stack,Matrix.of_apply,Equiv.symm_apply_apply]

theorem gram (w v : Fin n → Matrix (Fin L) (Fin N) ℂ) :
    (stack w)ᴴ * stack v = ∑ i, (w i)ᴴ * v i := by
  ext i j
  rw [Matrix.mul_apply,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,entry]

theorem left (x : Blocks n L) (w : Fin n → Matrix (Fin L) (Fin N) ℂ) :
    flat x * stack w = stack (fun i => ∑ j, x i j * w j) := by
  ext a b
  obtain ⟨⟨i,p⟩,rfl⟩ := finProdFinEquiv.surjective a
  rw [Matrix.mul_apply,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simp only [entry,MatrixFlatten.entry,Matrix.sum_apply,Matrix.mul_apply]

theorem right (w : Fin n → Matrix (Fin L) (Fin N) ℂ) (x : Mat N) :
    stack w * x = stack (fun i => w i * x) := by
  ext i j
  simp [stack,Matrix.mul_apply]

theorem sub (w v : Fin n → Matrix (Fin L) (Fin N) ℂ) :
    stack w - stack v = stack (fun i => w i - v i) := by
  ext i j
  rfl

theorem sum {ι : Type} [Fintype ι] (w : ι → Fin n → Matrix (Fin L) (Fin N) ℂ) :
    ∑ i, stack (w i) = stack (fun j => ∑ i, w i j) := by
  ext i j
  simp [stack,Matrix.sum_apply]

end
end Microstates.StackColumns
