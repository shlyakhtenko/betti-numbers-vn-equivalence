import Mathlib.GroupTheory.FreeGroup.Basic

/-! Every nontrivial element of the free group on I × J is a product of
nonidentity blocks in the free groups on the individual copies of J,
with adjacent indices distinct. Only existence is needed. -/
namespace Microstates.FreeBlocks
variable {I J : Type}
def row (i : I) : FreeGroup J →* FreeGroup (I × J) := FreeGroup.map (Prod.mk i)

inductive Reduced : I → FreeGroup (I × J) → Prop
  | single (i : I) {a : FreeGroup J} (ha : a ≠ 1) : Reduced i (row i a)
  | cons {i j : I} {a : FreeGroup J} {g} (ha : a ≠ 1) (ne : i ≠ j)
      (tail : Reduced j g) : Reduced i (row i a*g)

def Normal (g : FreeGroup (I × J)) := g = 1 ∨ ∃ i, Reduced i g

theorem prepend (i : I) (a : FreeGroup J) {g : FreeGroup (I × J)} (h : Normal g) :
    Normal (row i a * g) := by
  by_cases ha : a = 1
  · rw [ha,map_one,one_mul]; exact h
  rcases h with rfl | ⟨j,hj⟩
  · rw [mul_one]; exact Or.inr ⟨i,.single i ha⟩
  by_cases ne : i = j
  · subst j
    cases hj with
    | @single _ b _ =>
      rw [← map_mul]
      by_cases e : a*b = 1
      · left; rw [e,map_one]
      · exact Or.inr ⟨i,.single i e⟩
    | @cons _ k b w _ nk tail =>
      rw [← mul_assoc,← map_mul]
      by_cases e : a*b = 1
      · rw [e,map_one,one_mul]; exact Or.inr ⟨k,tail⟩
      · exact Or.inr ⟨i,.cons e nk tail⟩
  · exact Or.inr ⟨i,.cons ha ne hj⟩

theorem decompose {g : FreeGroup (I × J)} (hg : g ≠ 1) : ∃ i, Reduced i g := by
  suffices h : ∀ x, Normal x → Normal (g*x) by
    have e := h 1 (Or.inl rfl)
    rw [mul_one] at e
    exact e.resolve_left hg
  clear hg
  induction g using FreeGroup.induction_on with
  | C1 => intro x h; rwa [one_mul]
  | of a =>
    intro x h
    have e := prepend a.1 (FreeGroup.of a.2) h
    simpa only [row,FreeGroup.map.of] using e
  | inv_of a _ =>
    intro x h
    have e := prepend a.1 (FreeGroup.of a.2)⁻¹ h
    simpa only [map_inv,row,FreeGroup.map.of] using e
  | mul a b ha hb =>
    intro x h; rw [mul_assoc]; exact ha _ (hb x h)

end Microstates.FreeBlocks
