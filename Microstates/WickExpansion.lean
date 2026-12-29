import Microstates.WickChain

namespace Microstates.WickExpansion
open FreeConjugation WickChain
noncomputable section
variable {A ι : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {τ : A →ₗ[ℂ] ℂ} {D : Option ι → StarSubalgebra ℂ A} {j : ι} {s : A}

inductive Pair (τ : A →ₗ[ℂ] ℂ) (D : Option ι → StarSubalgebra ℂ A)
    (j : ι) (s : A) : A → A → Prop where
  | vac : Pair τ D j s 1 0
  | basic {i x y} : Chain τ D j s i x y → Pair τ D j s x y
  | add {x y a b} : Pair τ D j s x y → Pair τ D j s a b → Pair τ D j s (x+a) (y+b)
  | smul (c : ℂ) {x y} : Pair τ D j s x y → Pair τ D j s (c • x) (c • y)

theorem trace (hf : Free τ D) (hs : s ∈ D (some j)) (hw : Standard τ s)
    {x y} (h : Pair τ D j s x y) : τ (s*x) = τ y := by
  induction h with
  | vac => rw [mul_one,centered hw,map_zero]
  | basic t => exact identity hf hs hw t
  | add _ _ a b => rw [mul_add,map_add,map_add,a,b]
  | smul c _ ih => rw [mul_smul_comm,map_smul,map_smul,ih]

theorem fresh (h1 : τ 1 = 1) {i k a x y} (ne : i ≠ some j)
    (ha : a ∈ D i) (hne : i ≠ k) (t : Chain τ D j s k x y) :
    Pair τ D j s (a*x) (a*y) := by
  have hc : a - τ a • (1 : A) ∈ D i := sub_mem ha ((D i).smul_mem (D i).one_mem _)
  have hz : τ (a - τ a • (1 : A)) = 0 := by simp [h1]
  simpa only [sub_mul,smul_mul_assoc,one_mul,sub_add_cancel] using
    Pair.add (.basic (.other ne hc hz hne t)) (.smul (τ a) (.basic t))

theorem scalar (h1 : τ 1 = 1) {i a} (ne : i ≠ some j) (ha : a ∈ D i) :
    Pair τ D j s a 0 := by
  have hc : a - τ a • (1 : A) ∈ D i := sub_mem ha ((D i).smul_mem (D i).one_mem _)
  have hz : τ (a - τ a • (1 : A)) = 0 := by simp [h1]
  simpa using Pair.add (Pair.basic (s := s) (.base ne hc hz)) (.smul (τ a) .vac)

theorem other (h1 : τ 1 = 1) {i a x y} (ne : i ≠ some j)
    (ha : a ∈ D i) (h : Pair τ D j s x y) : Pair τ D j s (a*x) (a*y) := by
  induction h with
  | vac => rw [mul_one,mul_zero]; exact scalar h1 ne ha
  | @basic k x y t =>
    by_cases e : i = k
    · subst k
      cases t with
      | base _ hb _ => rw [mul_zero]; exact scalar h1 ne (mul_mem ha hb)
      | other _ hb _ hk t =>
        rw [← mul_assoc,← mul_assoc]
        exact fresh h1 ne (mul_mem ha hb) hk t
      | pure => exact (ne rfl).elim
      | block => exact (ne rfl).elim
    · exact fresh h1 ne ha e t
  | add _ _ h k => rw [mul_add,mul_add]; exact .add h k
  | smul c _ h => rw [mul_smul_comm,mul_smul_comm]; exact .smul c h

theorem raise {k x y} (t : Chain τ D j s k x y) :
    Pair τ D j s (s*x) (s*y) := by
  by_cases e : some j = k
  · subst k
    cases t with
    | base ne => exact (ne rfl).elim
    | other ne => exact (ne rfl).elim
    | pure n =>
      rw [recurrence]
      cases n with
      | zero =>
        simpa only [wick,mul_one,add_zero] using
          Pair.add (Pair.basic (τ := τ) (D := D) (j := j) (s := s) (.pure 1)) .vac
      | succ n =>
        rw [recurrence s n]
        exact .add (.basic (.pure (n+2))) (.basic (.pure n))
    | block n ne t =>
      rw [← mul_assoc,← mul_assoc,recurrence,add_mul,add_mul]
      refine .add (.basic (.block (n+1) ne t)) ?_
      cases n with
      | zero => rw [wick,one_mul,one_mul]; exact .basic t
      | succ n => exact .basic (.block n ne t)
  · exact .basic (.block 0 e t)

theorem special (h1 : τ 1 = 1) (hf : Free τ D) (hs : s ∈ D (some j))
    (hw : Standard τ s) {x y} (h : Pair τ D j s x y) :
    Pair τ D j s (s*x) (s*y + τ x • (1 : A)) := by
  induction h with
  | vac => rw [mul_one,mul_zero,h1,one_smul,zero_add]; exact .basic (.pure 0)
  | basic t =>
    rw [hf (reduced hs hw t).1,zero_smul,add_zero]
    exact raise t
  | add _ _ h k =>
    rw [mul_add,mul_add,map_add,add_smul,add_add_add_comm]
    exact .add h k
  | smul c _ h =>
    rw [mul_smul_comm,mul_smul_comm,map_smul,smul_eq_mul,mul_smul,← smul_add]
    exact .smul c h

end
end Microstates.WickExpansion
