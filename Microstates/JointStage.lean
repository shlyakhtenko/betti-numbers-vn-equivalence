import Microstates.LocalWords
import Microstates.NielsenShear

namespace Microstates.JointStage
open StageModel LocalWords SemidirectProduct
open Monoid (Coprod)
noncomputable section

def family (i : Fin 3 × Bool) : Subgroup K := if i.2 then H else ⊥
abbrev J := NielsenShear.Joint LocalWords.G
abbrev S := Stage family
abbrev incl : LocalWords.G →* J := Coprod.inl
abbrev noise (j : Fin 3) : J := NielsenShear.fresh j

def toStage : J →* S :=
  Coprod.lift (liftStage LocalWords.family inr (fun j => letter family (j,true))
    (fun j _ h => relation family (j,true) h))
    (FreeGroup.lift (fun j => letter family (j,false)))

theorem on_base (k : K) : toStage (incl (inr k)) = inr k := by
  rw [incl,toStage,Coprod.lift_apply_inl,lift_base]

theorem on_old (j : Fin 3) :
    toStage (incl (letter LocalWords.family j)) = letter family (j,true) := by
  rw [incl,toStage,Coprod.lift_apply_inl,lift_letter]

theorem on_new (j : Fin 3) : toStage (noise j) = letter family (j,false) := by
  rw [noise,NielsenShear.fresh,toStage,Coprod.lift_apply_inr,FreeGroup.lift_apply_of]

def fromStage : S →* J :=
  liftStage family (incl.comp inr)
    (fun i => if i.2 then incl (letter LocalWords.family i.1) else noise i.1) (by
      rintro ⟨j,_|_⟩ k hk
      · have e : k = 1 := hk
        rw [e,map_one]
        exact Commute.one_left _
      · exact (relation LocalWords.family j (g := k) hk).map incl)

theorem undo : fromStage.comp toStage = MonoidHom.id _ := by
  apply Coprod.hom_ext
  · apply StageModel.unique
    · intro k
      change fromStage (toStage (incl (inr k))) = _
      rw [on_base,fromStage,lift_base]; rfl
    · intro i
      change fromStage (toStage (incl (letter LocalWords.family i))) = _
      rw [on_old,fromStage,lift_letter]; rfl
  · apply FreeGroup.ext_hom
    intro j
    change fromStage (toStage (noise j)) = _
    rw [on_new,fromStage,lift_letter]; rfl

theorem redo : toStage.comp fromStage = MonoidHom.id _ := by
  apply StageModel.unique
  · intro k
    rw [MonoidHom.comp_apply,fromStage,lift_base,MonoidHom.comp_apply,on_base]; rfl
  · rintro ⟨j,b⟩
    rw [MonoidHom.comp_apply,fromStage,lift_letter]
    cases b
    · exact on_new j
    · exact on_old j

def equiv : J ≃* S where
  toFun := toStage
  invFun := fromStage
  left_inv x := DFunLike.congr_fun undo x
  right_inv x := DFunLike.congr_fun redo x
  map_mul' := map_mul _

end
end Microstates.JointStage
