import Microstates.LocalWords

namespace Microstates.WordRetraction
open LocalWords StageModel SemidirectProduct
noncomputable section

def pair : FreeGroup Bool →* G :=
  FreeGroup.lift (fun i => if i then a else b)

def retract : G →* FreeGroup Bool :=
  liftStage family 1 (fun i => if i = 0 then FreeGroup.of true * (FreeGroup.of false)⁻¹
    else if i = 1 then 1 else FreeGroup.of false) (by intro i g _; exact Commute.one_left _)

theorem images : retract a = FreeGroup.of true ∧ retract b = FreeGroup.of false := by
  have hb : retract b = FreeGroup.of false := by
    rw [b,map_mul,map_mul,map_inv,retract,lift_base,lift_letter]
    simp
  refine ⟨?_,hb⟩
  rw [a,map_mul,map_mul,hb,x,y,retract,lift_letter,lift_letter]
  simp

theorem free : Function.Injective pair := by
  have e : retract.comp pair = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,pair,FreeGroup.lift_apply_of]
    cases i
    · exact images.2
    · exact images.1
  exact Function.LeftInverse.injective (g := retract) (fun g => DFunLike.congr_fun e g)

end
end Microstates.WordRetraction
