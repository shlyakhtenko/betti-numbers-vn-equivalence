import Microstates.CountableInside
import Microstates.ShuffleDiagram

namespace Microstates.DoubleFree
open Monoid.Coprod ShuffleDiagram
noncomputable section
abbrev F := FreeGroup ℕ

def join : T F →* F :=
  lift (FreeGroup.map (slot 0 Sum.inl)) (FreeGroup.map (slot 0 Sum.inr))

def split : F →* T F := FreeGroup.lift (fun i =>
  Sum.elim (fun j => inl (FreeGroup.of j)) (fun j => inr (FreeGroup.of j))
    (FreeShuffle.shuffle 0 i))

theorem undo (x : T F) : split (join x) = x := by
  suffices e : split.comp join = MonoidHom.id _ from DFunLike.congr_fun e x
  apply unique
  · suffices e : (split.comp join).comp (inl : F →* T F) = inl from fun x => DFunLike.congr_fun e x
    apply FreeGroup.ext_hom
    intro i
    simp [join,split,FreeGroup.map.of,slot]
  · intro i
    simp [letter,join,split,FreeGroup.map.of,slot]

theorem injective : Function.Injective join := Function.LeftInverse.injective undo

theorem onto : Function.Surjective join := by
  suffices h : join.comp split = MonoidHom.id _ from
    fun x => ⟨split x,DFunLike.congr_fun h x⟩
  apply FreeGroup.ext_hom
  intro i
  rw [MonoidHom.comp_apply,split,FreeGroup.lift_apply_of,MonoidHom.id_apply]
  generalize he : FreeShuffle.shuffle 0 i = a
  have e := congrArg (FreeShuffle.shuffle 0).symm he
  rw [Equiv.symm_apply_apply] at e
  cases a <;> simp [join,FreeGroup.map.of,slot,← e]

theorem inside : Function.Injective (CountableInside.embed.comp join) :=
  CountableInside.injective.comp injective

end
end Microstates.DoubleFree
