import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

namespace Microstates.NielsenShear
open Monoid.Coprod
noncomputable section
variable {G : Type*} [Group G]
abbrev Joint (G : Type*) [Group G] := Monoid.Coprod G (FreeGroup (Fin 3))

def fresh (j : Fin 3) : Joint G := inr (FreeGroup.of j)

def shift (j : Fin 3) (w : G) : Joint G →* Joint G :=
  Monoid.Coprod.lift inl (FreeGroup.lift (fun i => if i = j then fresh i * inl w else fresh i))

theorem fixed (j : Fin 3) (w g : G) : shift j w (inl g) = inl g := rfl

theorem letter (j : Fin 3) (w : G) (i : Fin 3) :
    shift j w (fresh i) = if i = j then fresh i * inl w else fresh i := by
  rw [shift,fresh,lift_apply_inr,FreeGroup.lift_apply_of]
  rfl

theorem inverse (j : Fin 3) (w v : G) (h : w*v = 1) :
    (shift j w).comp (shift j v) = MonoidHom.id _ := by
  apply Monoid.Coprod.hom_ext
  · rfl
  apply FreeGroup.ext_hom
  intro i
  change shift j w (shift j v (fresh i)) = fresh i
  by_cases e : i = j
  · simp only [letter,e,if_true,map_mul,fixed,mul_assoc,← map_mul inl,h,map_one,mul_one]
  · simp [letter,e]

def shear (j : Fin 3) (w : G) : Joint G ≃* Joint G where
  toFun := shift j w⁻¹
  invFun := shift j w
  left_inv g := DFunLike.congr_fun (inverse j w w⁻¹ (mul_inv_cancel w)) g
  right_inv g := DFunLike.congr_fun (inverse j w⁻¹ w (inv_mul_cancel w)) g
  map_mul' := map_mul _

end
end Microstates.NielsenShear
