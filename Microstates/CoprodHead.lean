import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coprod.Basic

namespace Microstates.CoprodHead
open Monoid Monoid.CoprodI
open scoped Classical
noncomputable section
variable {I : Type*} {D : I → Type*} [∀ i, Group (D i)]

def head (x : CoprodI D) := (Word.equiv x).fstIdx

theorem empty : head (1 : CoprodI D) = none := by
  have h : Word.equiv (1 : CoprodI D) = Word.empty :=
    Word.equiv.apply_symm_apply Word.empty
  rw [head,h]
  rfl

theorem prepend {i : I} (x : D i) (hx : x ≠ 1) (y : CoprodI D)
    (hy : head y ≠ some i) : head (of x * y) = some i := by
  let w := Word.cons x (Word.equiv y) hy hx
  have h : Word.equiv.symm w = of x * y := by
    change w.prod = _
    rw [show w = Word.cons x (Word.equiv y) hy hx from rfl,Word.prod_cons]
    exact congrArg (of x * ·) (Word.equiv.symm_apply_apply y)
  rw [head,← h,Equiv.apply_symm_apply]
  exact Word.fstIdx_cons _ _ _ _

universe u
variable {G L : Type u} [Group G] [Group L]

def side (G L : Type u) : Option Unit → Type u
  | none => G
  | some _ => L

instance sideGroup (i : Option Unit) : Group (side G L i) := by
  cases i
  · exact ‹Group G›
  · exact ‹Group L›

def letter : (i : Option Unit) → side G L i →* Coprod G L
  | none => Coprod.inl
  | some _ => Coprod.inr

def project : Coprod G L →* CoprodI (side G L) :=
  Coprod.lift (of (M := side G L) (i := none)) (of (M := side G L) (i := some ()))

theorem project_letter (i : Option Unit) (x : side G L i) :
    project (letter i x) = of x := by
  cases i with
  | none =>
    exact Coprod.lift_apply_inl
      (of (M := side G L) (i := none) : G →* CoprodI (side G L))
      (of (M := side G L) (i := some ()) : L →* CoprodI (side G L)) x
  | some j =>
    cases j
    exact Coprod.lift_apply_inr
      (of (M := side G L) (i := none) : G →* CoprodI (side G L))
      (of (M := side G L) (i := some ()) : L →* CoprodI (side G L)) x

def color (g : Coprod G L) := head (project g)

theorem one : color (1 : Coprod G L) = none := by rw [color,map_one,empty]

theorem shift (i : Option Unit) (x : side G L i) (hx : x ≠ 1)
    (y : Coprod G L) (hy : color y ≠ some i) :
    color (letter i x * y) = some i := by
  rw [color,map_mul,project_letter]
  exact prepend x hx _ hy

end
end Microstates.CoprodHead
