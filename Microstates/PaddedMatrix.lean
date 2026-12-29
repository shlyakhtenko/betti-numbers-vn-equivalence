import Microstates.BlockRecovery
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Matrix.Order

namespace Microstates.PaddedMatrix
open MatrixTuple Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N K : ℕ} (m : ℕ)
local instance matCStar (N : ℕ) : CStarAlgebra (Mat N) where

def idx (N K m : ℕ) : (Fin N ⊕ Fin K × Fin m) ≃ Fin (N+K*m) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def raw (x : Mat N) (y : Mat K) :=
  Matrix.fromBlocks x 0 0 (Matrix.blockDiagonal (fun _ : Fin m => y))

def pad (x : Mat N) (y : Mat K) : Mat (N+K*m) :=
  (raw m x y).submatrix (idx N K m).symm (idx N K m).symm

theorem mul (x a : Mat N) (y b : Mat K) :
    pad m (x*a) (y*b) = pad m x y * pad m a b := by
  unfold pad
  rw [submatrix_mul_equiv]
  simp [raw,fromBlocks_multiply,blockDiagonal_mul]

theorem one : pad m (1 : Mat N) (1 : Mat K) = 1 := by
  unfold pad raw
  rw [show (fun _ : Fin m => (1 : Mat K)) = 1 from rfl,blockDiagonal_one,fromBlocks_one,
    submatrix_one _ (Equiv.injective _)]

theorem adj (x : Mat N) (y : Mat K) : pad m (star x) (star y) = star (pad m x y) := by
  simp [pad,raw,Matrix.star_eq_conjTranspose,fromBlocks_conjTranspose,blockDiagonal_conjTranspose]

def hom (N K : ℕ) : (Mat N × Mat K) →⋆ₐ[ℂ] Mat (N+K*m) where
  toFun a := pad m a.1 a.2
  map_one' := one m
  map_zero' := by simp [pad,raw,show (fun _ : Fin m => (0 : Mat K)) = 0 from rfl]
  map_mul' a b := mul m _ _ _ _
  map_add' a b := by
    change pad m (a.1+b.1) (a.2+b.2) = _
    have e : raw m (a.1+b.1) (a.2+b.2) = raw m a.1 a.2 + raw m b.1 b.2 := by
      unfold raw
      rw [fromBlocks_add,zero_add,zero_add,← blockDiagonal_add]
      rfl
    unfold pad
    rw [e]
    rfl
  commutes' c := by
    change pad m (algebraMap ℂ _ c) (algebraMap ℂ _ c) = _
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    conv_rhs => rw [← one m (N := N) (K := K)]
    have e : raw m (c • (1 : Mat N)) (c • (1 : Mat K)) = c • raw m (1 : Mat N) (1 : Mat K) := by
      unfold raw
      rw [fromBlocks_smul,smul_zero,smul_zero,← blockDiagonal_smul]
      rfl
    unfold pad
    rw [e]
    rfl
  map_star' a := adj m _ _

theorem bound (x : Mat N) (y : Mat K) : ‖pad m x y‖ ≤ max ‖x‖ ‖y‖ :=
  NonUnitalStarAlgHom.norm_apply_le (hom m N K) (x,y)

end
end Microstates.PaddedMatrix
