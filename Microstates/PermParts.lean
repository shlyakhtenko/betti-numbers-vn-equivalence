import Microstates.PermTrace
import Microstates.CartesianTuple
import Microstates.MicrostateProfile

namespace Microstates.PermParts
open MatrixTuple CartesianTuple MicrostateProfile PermTrace Equiv VelocityPair
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 800000
variable {A : Type} [Ring A] [Star A] [Algebra ℂ A] {m N : ℕ}

def coords (z : Fin m → A) := parts z (fun i => star (z i))

theorem herm (z : Fin m → Mat N) (j) : (coords z j).IsHermitian := by
  change star (coords z j) = coords z j
  cases j using Fin.addCases with
  | left i =>
    rw [coords,parts,Fin.append_left,star_smul,star_add,star_star,add_comm]
    simp
  | right i =>
    rw [coords,parts,Fin.append_right,star_smul,star_sub,star_star,
      ← neg_sub (z i),smul_neg,← neg_smul]
    simp [Complex.conj_I,neg_div]

def linear (N : ℕ) : Mat N →ₗ[ℂ] ℂ :=
  (N : ℂ)⁻¹ • Matrix.traceLinearMap (Fin N) ℂ ℂ

theorem linear_apply (x : Mat N) : linear N x = tr x := by
  change (N : ℂ)⁻¹ * Matrix.trace x = _
  rw [tr, div_eq_inv_mul]

theorem bounded (a : Fin m → Perm (Fin N)) (j : Fin (m+m)) :
    ‖coords (fun i => P N (a i)) j‖ ≤ 1 := by
  cases j using Fin.addCases with
  | left i =>
    rw [coords,parts,Fin.append_left,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    have h := contractive (a i)
    have h' := norm_add_le (P N (a i)) (star (P N (a i)))
    rw [norm_star] at h'
    linarith
  | right i =>
    rw [coords,parts,Fin.append_right,norm_smul,norm_div,norm_neg,Complex.norm_I,Complex.norm_ofNat]
    have h := contractive (a i)
    have h' := norm_sub_le (P N (a i)) (star (P N (a i)))
    rw [norm_star] at h'
    linarith

def test (φ : A →ₗ[ℂ] ℂ) (z : Fin m → A) (w : List (Fin (m+m))) (b : A) :
    A →ₗ[ℂ] ℂ where
  toFun y := φ (word (coords z) w * (y * b))
  map_add' x y := by rw [add_mul, mul_add, map_add]
  map_smul' r x := by rw [smul_mul_assoc, mul_smul_comm, map_smul]; rfl

theorem append (φ : A →ₗ[ℂ] ℂ) (z : Fin m → A) (w : List (Fin (m+m))) (b : A) (j) :
    φ (word (coords z) (w ++ [j]) * b) = test φ z w b (coords z j) := by
  simp [word,test,mul_assoc]

theorem combine {B : Type} [Ring B] [Star B] [Algebra ℂ B] (f : A →ₗ[ℂ] ℂ) (l : B →ₗ[ℂ] ℂ)
    (z : Fin m → A) (y : Fin m → B) {r : ℝ} (j : Fin (m+m))
    (h : ∀ i, ‖f (z i) - l (y i)‖ ≤ r ∧ ‖f (star (z i)) - l (star (y i))‖ ≤ r) :
    ‖f (coords z j) - l (coords y j)‖ ≤ r := by
  cases j using Fin.addCases with
  | left i =>
    simp only [coords, parts, Fin.append_left, map_smul, map_add, ← smul_sub]
    rw [add_sub_add_comm,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    linarith [(norm_add_le _ _).trans (add_le_add (h i).1 (h i).2)]
  | right i =>
    simp only [coords, parts, Fin.append_right, map_smul, map_sub, ← smul_sub]
    rw [sub_sub_sub_comm,norm_smul,norm_div,norm_neg,Complex.norm_I,Complex.norm_ofNat]
    linarith [(norm_sub_le _ _).trans (add_le_add (h i).1 (h i).2)]

end
end Microstates.PermParts
