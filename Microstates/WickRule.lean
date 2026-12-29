import Microstates.CyclicRecursion
import Microstates.WickExpansion

/-! Scalar free integration by parts, with one term per occurrence. -/
namespace Microstates.WickRule
open FreeConjugation WickChain WickExpansion TraceRecursion MicrostateProfile UniformLift
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] {n r : ℕ} (τ : A →ₗ[ℂ] ℂ)

def strip (Y : Fin n → A) (j : Fin n) (w : List (Fin n)) :=
  ((cuts j w).map fun q => τ (word Y q.2) • word Y q.1).sum

theorem step (Y : Fin n → A) (j i : Fin n) (w : List (Fin n)) :
    strip τ Y j (i :: w) =
      Y i * strip τ Y j w + if i = j then τ (word Y w) • (1 : A) else 0 := by
  have he (l : List (List (Fin n) × List (Fin n))) :
      ((l.map fun q => (i :: q.1,q.2)).map fun q => τ (word Y q.2) • word Y q.1).sum =
        Y i * (l.map fun q => τ (word Y q.2) • word Y q.1).sum := by
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih,word_cons,mul_add,mul_smul_comm]
  rw [strip,cuts,List.map_append,List.sum_append,he,add_comm]
  split_ifs <;> simp [strip]

theorem evaluate (Y : Fin n → A) (j : Fin n) (w : List (Fin n)) :
    τ (strip τ Y j w) =
      ((cuts j w).map fun q => τ (word Y q.1) * τ (word Y q.2)).sum := by
  unfold strip
  induction cuts j w with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons,List.sum_cons,map_add,map_smul,smul_eq_mul]
    rw [ih,mul_comm (τ (word Y q.2))]

variable {τ} {D : Option ℕ → StarSubalgebra ℂ A} {S : ℕ → A} {X : Fin n → A}

theorem expand (h1 : τ 1 = 1) (hf : Free τ D)
    (hx : ∀ i, X i ∈ D none) (hs : ∀ i, S i ∈ D (some i))
    (hw : ∀ i, Standard τ (S i)) (j : Fin r) (w : List (Fin (n+r))) :
    Pair τ D j.val (S j) (word (joint X S r) w) (strip τ (joint X S r) (Fin.natAdd n j) w) := by
  induction w with
  | nil => exact .vac
  | cons i w ih =>
    rw [word_cons,step]
    cases i using Fin.addCases with
    | left k =>
      have hne : Fin.castAdd r k ≠ Fin.natAdd n j := by
        intro h
        have he := congrArg Fin.val h
        simp only [Fin.val_castAdd,Fin.val_natAdd] at he
        omega
      rw [if_neg hne,add_zero]
      simpa only [joint,Fin.append_left] using other h1 (by simp) (hx k) ih
    | right k =>
      by_cases h : k = j
      · subst k
        rw [if_pos rfl]
        simpa only [joint,Fin.append_right] using special h1 hf (hs j) (hw j) ih
      · have hn : k.val ≠ j.val := fun e => h (Fin.ext e)
        simpa [joint,h] using other h1 (by simpa using hn) (hs k) ih

variable [PartialOrder A] {φ : A →ₚ[ℂ] ℂ}

theorem rule (h1 : φ 1 = 1) (hf : Free φ.toLinearMap D)
    (hx : ∀ i, X i ∈ D none) (hs : ∀ i, S i ∈ D (some i))
    (hw : ∀ i, Standard φ.toLinearMap (S i)) :
    CyclicRecursion.semicircularRule φ X S := by
  intro r j w
  exact (WickExpansion.trace hf (hs j) (hw j) (expand h1 hf hx hs hw j w)).trans
    (evaluate φ.toLinearMap (joint X S r) (Fin.natAdd n j) w)

end
end Microstates.WickRule
