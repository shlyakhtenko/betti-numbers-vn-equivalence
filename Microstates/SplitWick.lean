import Microstates.CountableWick
import Microstates.CoprodFree

namespace Microstates.SplitWick
open Monoid CountableWick
open CStarAbsorption Complementation StageIdentification CanonicalTrace CyclicFamily
  MomentClosure FreeConjugation
open scoped ComplexOrder Classical
noncomputable section
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
set_option maxHeartbeats 1800000
local notation "τ" => (state F)

abbrev H := Coprod Z F

def join : H →* F := Coprod.lift (letter none)
  (FreeGroup.lift fun n : ℕ => FreeGroup.of (n+1))

def divide : F →* H := FreeGroup.lift fun
  | 0 => Coprod.inl (Multiplicative.ofAdd 1)
  | n+1 => Coprod.inr (FreeGroup.of n)

theorem left : divide.comp join = MonoidHom.id H := by
  apply Coprod.hom_ext
  · apply MonoidHom.ext
    intro x
    change divide ((FreeGroup.of 0)^x.toAdd) = Coprod.inl x
    rw [map_zpow,divide,FreeGroup.lift_apply_of]
    change (Coprod.inl (Multiplicative.ofAdd (1:ℤ)) : H)^x.toAdd = Coprod.inl x
    rw [← map_zpow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp
  · apply FreeGroup.ext_hom
    intro n
    simp [join, divide]

def v := (regular F).comp join
def block (i : Option Unit) := RegularBase.part (v.comp (CoprodHead.letter i))
def P (i : Option Unit) := BoundedClosure.algebra τ (block i)

theorem independent : Free (state F).positiveMap.toLinearMap P := by
  apply WickJoint.freeClosure
  apply CoprodFree.test τ v block (fun _ => RingDensity.dense _)
  intro g hg
  have ne : join g ≠ 1 := by
    intro e
    have h := DFunLike.congr_fun left g
    change divide (join g) = g at h
    rw [e,map_one] at h
    exact hg h.symm
  exact groupVectorFunctional_regular_of_ne ne

theorem first : (u 0).val ∈ P none := by
  apply BoundedClosure.inc
  exact generator none

theorem remaining (n : ℕ) : (u (n+1)).val ∈ P (some ()) := by
  apply BoundedClosure.inc
  have h := RegularBase.mem (v.comp (CoprodHead.letter (some ()))) (FreeGroup.of n)
  change (regular F (join (Coprod.inr (FreeGroup.of n)))).val ∈ block (some ()) at h
  rw [join,Coprod.lift_apply_inr,FreeGroup.lift_apply_of] at h
  exact h

end
end Microstates.SplitWick
