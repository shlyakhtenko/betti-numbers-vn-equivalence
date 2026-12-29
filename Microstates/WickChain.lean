import Microstates.FreeConjugation

/-! A single distinguished semicircular variable. The second coordinate
records deletion of the last copy of that letter in a reduced Wick word. -/
namespace Microstates.WickChain
open FreeConjugation
noncomputable section
variable {A ι : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (τ : A →ₗ[ℂ] ℂ) (D : Option ι → StarSubalgebra ℂ A) (j : ι) (s : A)

/-- Monic Chebyshev polynomials of the second kind at variance one. -/
def wick : ℕ → A
  | 0 => 1
  | 1 => s
  | n+2 => s * wick (n+1) - wick n

def Standard : Prop := ∀ n : ℕ, τ (wick s (n+1)) = 0

omit [StarRing A] [StarModule ℂ A] [Algebra ℂ A] in
theorem recurrence (n : ℕ) : s * wick s (n+1) = wick s (n+2) + wick s n := by
  exact (sub_add_cancel (s * wick s (n+1)) (wick s n)).symm

variable {τ D j s}

theorem belongs (hs : s ∈ D (some j)) (n : ℕ) : wick s n ∈ D (some j) := by
  induction n using Nat.twoStepInduction with
  | zero => exact one_mem (D (some j))
  | one => exact hs
  | more n a b => exact sub_mem (mul_mem hs b) a

omit [StarRing A] [StarModule ℂ A] in
theorem centered (h : Standard τ s) : τ s = 0 := h 0

omit [StarRing A] [StarModule ℂ A] in
theorem variance (h : Standard τ s) (h1 : τ 1 = 1) : τ (s*s) = 1 := by
  have e := h 1
  change τ (s*s-1) = 0 at e
  rwa [map_sub,h1,sub_eq_zero] at e

inductive Chain (τ : A →ₗ[ℂ] ℂ) (D : Option ι → StarSubalgebra ℂ A)
    (j : ι) (s : A) : Option ι → A → A → Prop where
  | base {i a} : i ≠ some j → a ∈ D i → τ a = 0 → Chain τ D j s i a 0
  | other {i k a x y} : i ≠ some j → a ∈ D i → τ a = 0 → i ≠ k →
      Chain τ D j s k x y → Chain τ D j s i (a*x) (a*y)
  | pure (n : ℕ) : Chain τ D j s (some j) (wick s (n+1)) (wick s n)
  | block (n : ℕ) {k x y} : some j ≠ k → Chain τ D j s k x y →
      Chain τ D j s (some j) (wick s (n+1)*x) (wick s (n+1)*y)

def Tail (τ : A →ₗ[ℂ] ℂ) (D : Option ι → StarSubalgebra ℂ A)
    (i : Option ι) (y : A) := y = 0 ∨ y = 1 ∨ Reduced τ D i y

theorem prepend {i k a y} (ha : a ∈ D i) (ta : τ a = 0) (hne : i ≠ k)
    (hy : Tail τ D k y) : Tail τ D i (a*y) ∧ (Free τ D → τ (a*y) = 0) := by
  rcases hy with rfl | rfl | hy
  · simp [Tail]
  · rw [mul_one]
    exact ⟨Or.inr (Or.inr (.single ha ta)), fun _ => ta⟩
  · have h := Reduced.cons ha ta hne hy
    exact ⟨Or.inr (Or.inr h), fun hf => hf h⟩

theorem reduced (hs : s ∈ D (some j)) (hw : Standard τ s)
    {i x y} (h : Chain τ D j s i x y) : Reduced τ D i x ∧ Tail τ D i y := by
  induction h with
  | base _ ha ta => exact ⟨.single ha ta,Or.inl rfl⟩
  | other _ ha ta ne _ ih => exact ⟨.cons ha ta ne ih.1,(prepend ha ta ne ih.2).1⟩
  | pure n =>
    refine ⟨.single (belongs hs _) (hw n),Or.inr ?_⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr (.single (belongs hs _) (hw n))
  | block n ne _ ih =>
    exact ⟨.cons (belongs hs _) (hw n) ne ih.1,
      (prepend (belongs hs _) (hw n) ne ih.2).1⟩

theorem identity (hf : Free τ D) (hs : s ∈ D (some j)) (hw : Standard τ s)
    {i x y} (h : Chain τ D j s i x y) : τ (s*x) = τ y := by
  cases h with
  | base ne ha ta =>
    rw [map_zero]
    exact hf (.cons hs (centered hw) (Ne.symm ne) (.single ha ta))
  | other ne ha ta ne' t =>
    obtain ⟨u,v⟩ := reduced hs hw t
    exact (hf (.cons hs (centered hw) (Ne.symm ne) (.cons ha ta ne' u))).trans
      ((prepend ha ta ne' v).2 hf).symm
  | pure n => rw [recurrence,map_add,hw (n+1),zero_add]
  | block n ne t =>
    obtain ⟨u,v⟩ := reduced hs hw t
    rw [← mul_assoc,recurrence,add_mul,map_add,hf (.cons (belongs hs _) (hw (n+1)) ne u),
      zero_add,(prepend (belongs hs _) (hw n) ne v).2 hf]
    cases n with
    | zero => rw [wick,one_mul,hf u]
    | succ n => exact hf (.cons (belongs hs _) (hw n) ne u)

end
end Microstates.WickChain
