import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Basic

namespace Microstates.CountableInside
open Equiv
noncomputable section
abbrev F := FreeGroup ℕ
abbrev T := FreeGroup (Fin 2)
abbrev X := ℤ × F

def shift : Perm X where
  toFun x := (x.1+1,x.2)
  invFun x := (x.1-1,x.2)
  left_inv x := by simp
  right_inv x := by simp

def lamp : Perm X where
  toFun x := (x.1,FreeGroup.of x.1.toNat * x.2)
  invFun x := (x.1,(FreeGroup.of x.1.toNat)⁻¹ * x.2)
  left_inv x := by simp
  right_inv x := by simp

def act : T →* Perm X := FreeGroup.lift (fun i => if i = 0 then shift else lamp)
def label (n : ℕ) : T := (FreeGroup.of 0 ^ n)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 ^ n
def embed : F →* T := FreeGroup.lift label

theorem move (n : ℕ) (x : F) : (shift ^ n) (0,x) = ((n : ℤ),x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Perm.mul_apply,ih]; simp [shift]

theorem step (n : ℕ) (x : F) : act (label n) (0,x) = (0,FreeGroup.of n*x) := by
  have h : act (FreeGroup.of 1) = lamp := by simp [act]
  have k : act (FreeGroup.of 0) = shift := by simp [act]
  rw [label,map_mul,map_mul,map_inv,map_pow,h,k,Perm.mul_apply,Perm.mul_apply,move]
  apply (shift^n).injective
  rw [← Perm.mul_apply,mul_inv_cancel,Perm.one_apply,move]
  simp [lamp]

theorem apply_zero (g : F) (x : F) : act (embed g) (0,x) = (0,g*x) := by
  induction g using FreeGroup.induction_on generalizing x with
  | C1 => simp
  | of i => rw [embed,FreeGroup.lift_apply_of,step]
  | inv_of i ih =>
    rw [map_inv,map_inv]
    apply (act (embed (FreeGroup.of i))).injective
    rw [← Perm.mul_apply,mul_inv_cancel,Perm.one_apply,ih,mul_inv_cancel_left]
  | mul a b ha hb => rw [map_mul,map_mul,Perm.mul_apply,hb,ha,mul_assoc]

theorem injective : Function.Injective embed := by
  intro a b h
  have e := apply_zero a 1
  rw [h,apply_zero,mul_one,mul_one] at e
  exact congrArg Prod.snd e.symm

end
end Microstates.CountableInside
