import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Microstates.FreeCones

def Probability (G : Type) [Group G] : Prop :=
  ∃ m : Set G → ℝ, m Set.univ = 1 ∧ (∀ s, 0 ≤ m s) ∧
    (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t) ∧
    ∀ (g : G) (s : Set G), m ((g * ·) ⁻¹' s) = m s

abbrev F := FreeGroup (Fin 2)
def cone (i : Fin 2) (b : Bool) : Set F := {x | x.toWord.head? = some (i,b)}

theorem first (i : Fin 2) : (cone i false)ᶜ ⊆
    (FreeGroup.of i * ·) ⁻¹' (cone i true) := by
  intro x hx
  change x.toWord.head? ≠ some (i,false) at hx
  change (FreeGroup.of i * x).toWord.head? = some (i,true)
  rw [FreeGroup.toWord_mul,FreeGroup.toWord_of,List.singleton_append,FreeGroup.reduce.cons,
    FreeGroup.isReduced_iff_reduce_eq.mp FreeGroup.isReduced_toWord]
  cases he : x.toWord with
  | nil => rfl
  | cons a l =>
    obtain ⟨j,b⟩ := a
    rw [he] at hx
    cases b <;> simp_all
    simp [Ne.symm hx]

theorem disjoint {i j : Fin 2} {b c : Bool} (h : (i,b) ≠ (j,c)) :
    Disjoint (cone i b) (cone j c) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact h (Option.some.inj (Eq.trans (Eq.symm hx) hy))

theorem impossible : ¬ Probability F := by
  rintro ⟨m,one,pos,add,inv⟩
  have mono {S T : Set F} (h : S ⊆ T) : m S ≤ m T := by
    have e := add S (T \ S) Set.disjoint_sdiff_right
    rw [Set.union_diff_cancel h] at e
    linarith [pos (T \ S)]
  let C := fun i => cone i true ∪ cone i false
  have big (i : Fin 2) : 1 ≤ m (C i) := by
    have h := mono (first i)
    rw [inv] at h
    have e := add (cone i false) (cone i false)ᶜ disjoint_compl_right
    rw [Set.union_compl_self,one] at e
    unfold C
    rw [add _ _ (disjoint (by simp))]
    linarith
  have d : Disjoint (C 0) (C 1) := by
    simp only [C,Set.disjoint_union_left,Set.disjoint_union_right]
    exact ⟨⟨disjoint (by decide),disjoint (by decide)⟩,disjoint (by decide),disjoint (by decide)⟩
  have h := mono (Set.subset_univ (C 0 ∪ C 1))
  rw [one,add _ _ d] at h
  linarith [big 0,big 1]

end Microstates.FreeCones
