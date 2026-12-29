import Microstates.LocalModels
import Mathlib.Data.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Perm.Basic

namespace Microstates.Sofic
open LocalModels
universe u
variable {G : Type u} [Group G]

/-- Count exceptions on the finite permutation domain, without dividing by its size. -/
def IsSofic (G : Type u) [Group G] : Prop :=
  ∀ s : Set G, s.Finite → ∀ ε : ℝ, 0 < ε →
    ∃ (X : Type u) (_ : Finite X) (_ : Nonempty X) (p : G → Equiv.Perm X),
      p 1 = 1 ∧
      (∀ x ∈ s, ∀ y ∈ s,
        (Nat.card {i : X // p (x*y) i ≠ p x (p y i)} : ℝ) < ε * Nat.card X) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        (Nat.card {i : X // p x i = p y i} : ℝ) < ε * Nat.card X)

theorem exact_models (h : LEF G) (s : Set G) (hs : s.Finite) :
    ∃ (X : Type u) (_ : Finite X) (_ : Nonempty X) (p : G → Equiv.Perm X),
      p 1 = 1 ∧ (∀ x ∈ s, ∀ y ∈ s, ∀ i, p (x*y) i = p x (p y i)) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ i, p x i ≠ p y i) := by
  let t := insert (1 : G) (s ∪ Set.image2 (· * ·) s s)
  have ht : t.Finite := (hs.union (hs.image2 _ hs)).insert _
  have sub : s ⊆ t := fun _ hx => Set.mem_insert_of_mem _ (Or.inl hx)
  have ho : (1 : G) ∈ t := Set.mem_insert _ _
  obtain ⟨H,hH,hf,f,inj,prod⟩ := h t ht
  refine ⟨H,hf,⟨1⟩,fun x => Equiv.mulLeft (f x),?_,?_,?_⟩
  · have e := prod 1 ho 1 ho (by simpa only [one_mul] using ho)
    rw [one_mul] at e
    have u : f 1 = 1 := mul_left_cancel (e.symm.trans (mul_one _).symm)
    ext i
    exact (congrArg (· * i) u).trans (one_mul i)
  · intro x hx y hy i
    have m : x*y ∈ t := Set.mem_insert_of_mem _ (Or.inr ⟨x,hx,y,hy,rfl⟩)
    change f (x*y) * i = f x * (f y * i)
    rw [prod x (sub hx) y (sub hy) m,mul_assoc]
  · intro x hx y hy ne i e
    exact ne (inj (sub hx) (sub hy) (mul_right_cancel (show f x * i = f y * i from e)))

theorem of_lef (h : LEF G) : IsSofic G := by
  intro s hs ε hε
  obtain ⟨X,hf,hn,p,one,prod,sep⟩ := exact_models h s hs
  have small (P : X → Prop) (he : ∀ i, ¬ P i) :
      (Nat.card {i // P i} : ℝ) < ε * Nat.card X := by
    letI : IsEmpty {i // P i} := ⟨fun i => he i.val i.property⟩
    rw [Nat.card_of_isEmpty,Nat.cast_zero]
    exact mul_pos hε (Nat.cast_pos.mpr Nat.card_pos)
  exact ⟨X,hf,hn,p,one,fun x hx y hy => small _ (fun i e => e (prod x hx y hy i)),
    fun x hx y hy ne => small _ (sep x hx y hy ne)⟩

end Microstates.Sofic
