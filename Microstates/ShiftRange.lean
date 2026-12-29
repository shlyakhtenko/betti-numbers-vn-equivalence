import Microstates.LocalDensity
import Microstates.NielsenShear

namespace Microstates.ShiftRange
open Complementation NielsenShear
open scoped InnerProductSpace
noncomputable section
variable {D : Type*} [Group D]
local notation "W" => GroupHilbert D

theorem dense (g : D) (hg : Function.Injective (fun n : ℕ => g^n)) :
    DenseRange (1 + leftRegularOperator g : W →L[ℂ] W) := by
  let T : W →L[ℂ] W := 1 + leftRegularOperator g
  change Dense (↑(LinearMap.range T.toLinearMap) : Set W)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_eq_bot_iff,
    Submodule.orthogonal_closure]
  apply eq_bot_iff.mpr
  intro v hv
  have he (z : W) : ⟪z,v + leftRegular g⁻¹ v⟫_ℂ = 0 := by
    have h : ⟪z + leftRegularOperator g z,v⟫_ℂ = 0 := hv _ ⟨z,rfl⟩
    rw [inner_add_left,← ContinuousLinearMap.adjoint_inner_right (leftRegularOperator g) z v,
      leftRegularOperator_adjoint] at h
    rw [inner_add_right]
    exact h
  have e : leftRegular g⁻¹ v = -v :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact inner_self_eq_zero.mp (he _))
  have hi : Function.Injective (fun n : ℕ => (g⁻¹ ^ 2)^n) := by
    intro n m h
    simp only [← pow_mul,inv_pow,inv_inj] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hg h)
  apply InfiniteShift.fixed hi v
  rw [pow_two,leftRegular_mul,e,map_neg,e,neg_neg]

theorem fresh_powers (j : Fin 3) : Function.Injective (fun n : ℕ => (fresh j : Joint D)^n) := by
  let f : Joint D →* Multiplicative ℤ :=
    Monoid.Coprod.lift 1 (FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ)))
  have h : f (fresh j) = Multiplicative.ofAdd (1 : ℤ) := by
    unfold f
    rw [fresh,Monoid.Coprod.lift_apply_inr,FreeGroup.lift_apply_of]
  intro n m e
  have he := congrArg (fun a => (f a).toAdd) e
  simpa [map_pow,h] using he

end
end Microstates.ShiftRange
