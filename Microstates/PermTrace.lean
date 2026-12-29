import Microstates.PermError
import Microstates.MatrixTuple
import Mathlib.LinearAlgebra.Matrix.Permutation

namespace Microstates.PermTrace
open Equiv SoficModels MatrixTuple PermError
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {G : Type} [Group G] [DecidableEq G] {N : ℕ} {p : G → Perm (Fin N)}
    {s : Set G} {δ : ℝ}

abbrev P (N : ℕ) : Perm (Fin N) →* Mat N := Matrix.permMatrixHom

theorem adjoint (a : Perm (Fin N)) : star (P N a) = P N a⁻¹ :=
  Matrix.conjTranspose_permMatrix (R := ℂ) a⁻¹

theorem contractive (a : Perm (Fin N)) : ‖P N a‖ ≤ 1 :=
  Matrix.permMatrix_l2_opNorm_le (𝕜 := ℂ) a⁻¹

theorem trace (a : Perm (Fin N)) :
    Matrix.trace (P N a) = (Function.fixedPoints a).ncard := by
  have h : Function.fixedPoints ⇑(a⁻¹) = Function.fixedPoints ⇑a := by
    ext i
    change a.symm i = i ↔ a i = i
    rw [Equiv.symm_apply_eq, eq_comm]
  change Matrix.trace ((a⁻¹).permMatrix ℂ) = _
  rw [Matrix.trace_permutation, h]

theorem estimate (hp : Good s δ p) (hd : 0 ≤ δ) (hn : 0 < N)
    {g : G} (hg : g ∈ s) (a : Perm (Fin N)) :
    ‖tr (P N a) - (if g = 1 then 1 else 0)‖ ≤ err a (p g) / N + δ := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  rw [tr, trace]
  split_ifs with h
  · rw [h, hp.unit, div_sub_one (by exact_mod_cast hn.ne' : (N : ℂ) ≠ 0),
      norm_div, Complex.norm_natCast]
    apply le_add_of_le_of_nonneg _ hd
    have hu := PermError.unit a
    have he : (0 : ℝ) ≤ err a 1 := Nat.cast_nonneg _
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast N, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    exact le_of_eq (congrArg (· / (N : ℝ)) (by linarith))
  · rw [sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast,
      div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    exact PermError.fixed hp hg h a

end
end Microstates.PermTrace
