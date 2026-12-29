import Microstates.FreshWords
import Microstates.WickJoint

namespace Microstates.FreshPair
open FreeConjugation FreshWords CStarAbsorption
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] (τ : A →ₗ[ℂ] ℂ)
    (D : Option ℕ → StarSubalgebra ℂ A)

def pair : Option Unit → StarSubalgebra ℂ A
  | none => D none
  | some _ => rest D

def heads : Option Unit → Set A
  | none => {x | Reduced τ D none x}
  | some _ => {x | ∃ i, Reduced τ D (some i) x}

variable {τ D} {x y : A}

theorem past (a : x ∈ D none) (z : τ x = 0)
    (b : y ∈ Submodule.span ℂ (heads τ D (some ()))) :
    x*y ∈ Submodule.span ℂ (heads τ D none) := by
  induction b using Submodule.span_induction with
  | mem y h =>
    obtain ⟨i,v⟩ := h
    exact Submodule.subset_span (Reduced.cons (i := none) a z (by simp) v)
  | zero => simp
  | add _ _ _ _ f g => rw [mul_add]; exact add_mem f g
  | smul c _ _ f => rw [mul_smul_comm]; exact Submodule.smul_mem _ c f

theorem future (a : x ∈ Submodule.span ℂ (words τ D))
    (b : y ∈ Submodule.span ℂ (heads τ D none)) :
    x*y ∈ Submodule.span ℂ (heads τ D (some ())) := by
  induction a using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,v⟩ := h
    induction b using Submodule.span_induction with
    | mem y k => exact Submodule.subset_span ⟨i,FreshWords.append v k⟩
    | zero => simp
    | add _ _ _ _ f g => rw [mul_add]; exact add_mem f g
    | smul c _ _ f => rw [mul_smul_comm]; exact Submodule.smul_mem _ c f
  | zero => simp
  | add _ _ _ _ f g => rw [add_mul]; exact add_mem f g
  | smul c _ _ f => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c f

theorem group (u : τ 1 = 1) (hf : Free τ D) : Free τ (pair D) := by
  intro i x h
  have bound : Submodule.span ℂ (heads τ D i) ≤ LinearMap.ker τ := by
    apply Submodule.span_le.mpr
    cases i with
    | none => exact fun _ h => hf h
    | some => rintro _ ⟨_,w⟩; exact hf w
  apply bound
  clear bound
  induction h with
  | @single i x hx z =>
    cases i with
    | none => exact Submodule.subset_span (Reduced.single (i := none) hx z)
    | some =>
      apply Submodule.span_mono _ (centered u hf hx z)
      rintro _ ⟨k,w⟩
      exact ⟨k,reduced w⟩
  | @cons i j a b ha z ne _ ih =>
    rcases i with _ | ⟨⟩ <;> rcases j with _ | ⟨⟩
    · exact (ne rfl).elim
    · exact past ha z ih
    · exact future (centered u hf ha z) ih
    · exact (ne rfl).elim

theorem contains (D : Option ℕ → StarSubalgebra ℂ A) (n : ℕ) :
    D (some n) ≤ pair D (some ()) :=
  fun _ h => StarAlgebra.subset_adjoin ℂ {x | ∃ i, x ∈ D (some i)} ⟨n,h⟩

end
end Microstates.FreshPair
