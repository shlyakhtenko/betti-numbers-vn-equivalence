import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Data.Fintype.Pi

/-! Pairs of points numbered from zero. The second coordinate records
which of the two points is selected. Stage n has n+3 pairs. -/
namespace Microstates.StagePairs
noncomputable section
open Equiv
abbrev Points (n : ℕ) := Fin n × ZMod 2
abbrev A (n : ℕ) := Perm (Points (n+3))
abbrev Bits (k : ℕ) := Multiplicative (Fin k → ZMod 2)

variable {k n : ℕ}
def bit (x : Bits k) (i : Fin n) : ZMod 2 :=
  if h : i.val < k then x.toAdd ⟨i.val,h⟩ else 0

def flips (n k : ℕ) : Bits k →* Perm (Points n) where
  toFun x := {
    toFun := fun p => (p.1, bit x p.1 + p.2)
    invFun := fun p => (p.1, p.2 - bit x p.1)
    left_inv := by intro p; simp
    right_inv := by intro p; simp }
  map_one' := by ext p <;> simp [bit]
  map_mul' := by
    intro x y
    apply Perm.ext
    intro p
    change (_, bit (x*y) p.1 + p.2) = (p.1, bit x p.1 + (bit y p.1 + p.2))
    by_cases h : p.1.val < k <;> simp [bit,h,add_assoc]

theorem faithful (h : k ≤ n) : Function.Injective (flips n k) := by
  intro x y he
  apply Multiplicative.toAdd.injective
  funext i
  have e := congrArg (fun f : Perm (Points n) => (f (Fin.castLE h i,0)).2) he
  simpa [flips,bit,i.isLt] using e

abbrev D (n k : ℕ) := (flips n k).range

theorem order (h : k ≤ n) : Nat.card (D n k) = 2^k := by
  rw [← Nat.card_congr (MonoidHom.ofInjective (faithful h)).toEquiv,
    Nat.card_congr (Multiplicative.toAdd : Bits k ≃ (Fin k → ZMod 2)),
    Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

def unitBit (i : Fin k) : Bits k := Multiplicative.ofAdd (fun j => if j = i then 1 else 0)

def transposition (i : Fin n) : Perm (Points n) := Equiv.swap (i,0) (i,1)

theorem single (h : k ≤ n) (i : Fin k) :
    flips n k (unitBit i) = transposition (Fin.castLE h i) := by
  apply Perm.ext
  rintro ⟨j,b⟩
  by_cases e : j = Fin.castLE h i
  · subst j
    have hb : b = 0 ∨ b = 1 := by revert b; decide
    rcases hb with rfl | rfl
    · rw [transposition,Equiv.swap_apply_left]; simp [flips,bit,unitBit,i.isLt]
    · rw [transposition,Equiv.swap_apply_right]
      simp [flips,bit,unitBit,i.isLt,show (1:ZMod 2) + 1 = 0 by decide]
  · rw [transposition,Equiv.swap_apply_of_ne_of_ne (by simp [e]) (by simp [e])]
    change (j, bit (unitBit i) j + b) = (j,b)
    by_cases hj : j.val < k
    · have ne : (⟨j.val,hj⟩ : Fin k) ≠ i := fun eq => e (Fin.ext (congrArg (@Fin.val k) eq))
      simp [bit,hj,unitBit,ne]
    · simp [bit,hj]

theorem expand (x : Bits k) :
    x = ∏ i : Fin k, if x.toAdd i = 0 then (1 : Bits k) else unitBit i := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod]
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · have h : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases h (x.toAdd j) with e | e <;> simp [e,unitBit]
  · intro i _ ne
    split <;> simp [unitBit,Ne.symm ne]
  · simp

theorem generated (h : k ≤ n) :
    D n k = Subgroup.closure (Set.range (fun i : Fin k => transposition (Fin.castLE h i))) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    rw [expand x]
    rw [← Subgroup.mem_comap]
    apply Subgroup.prod_mem
    intro i _
    split
    · exact one_mem _
    · rw [Subgroup.mem_comap]
      exact Subgroup.subset_closure ⟨i,(single h i).symm⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨_,single h i⟩

end
end Microstates.StagePairs
