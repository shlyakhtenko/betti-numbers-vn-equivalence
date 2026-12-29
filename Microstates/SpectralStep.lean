import FreeComplements.Operator.ClosedCutoffBounds
import Mathlib.Tactic.Module

namespace Microstates.SpectralStep
open FreeComplements
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

theorem reduce (N : VonNeumannAlgebra H) (x : Op) (hx : x ∈ N) (h : 0 ≤ x)
    (t b : ℝ) (ht : 0 ≤ t) (hb : t ≤ b) (upper : x ≤ (b+t) • (1 : Op)) :
    ∃ p : Op, p ∈ N ∧ star p = p ∧ p*p = p ∧ 0 ≤ x-t • p ∧ x-t • p ≤ b • (1 : Op) := by
  let e := closedCutoffLimit x t
  let p := 1-e
  have se : star e = e := closedCutoffLimit_adjoint x t
  have ee : e*e = e := by simpa only [sq] using closedCutoffLimit_sq x h t
  have sp : star p = p := by unfold p; rw [star_sub,star_one,se]
  have ep : p*p = p := by unfold p; rw [sub_mul,one_mul,mul_sub,mul_one,ee,sub_self,sub_zero]
  have ce : e*x = x*e := (closedCutoffLimit_commute x t).eq
  have cp : p*x = x*p := by unfold p; rw [sub_mul,mul_sub,one_mul,mul_one,ce]
  refine ⟨p,N.sub_mem N.one_mem (closedCutoffLimit_mem N x hx t),sp,ep,
    sub_nonneg.mpr (closedCutoffLimit_complement_lower x h ht),?_⟩
  have h₁ : x*e ≤ b • e := (closedCutoffLimit_mul_upper x h t).trans
    (smul_le_smul_of_nonneg_right hb (closedCutoffLimit_spec x t).1)
  have h₂ := star_left_conjugate_le_conjugate upper p
  rw [sp,cp,mul_assoc,ep,mul_smul_comm,mul_one,smul_mul_assoc,ep] at h₂
  have sum := add_le_add h₁ h₂
  rw [← mul_add,add_smul,← add_assoc,← smul_add,show e+p = 1 by unfold p; abel,mul_one] at sum
  exact sub_le_iff_le_add.mpr sum

end Microstates.SpectralStep
