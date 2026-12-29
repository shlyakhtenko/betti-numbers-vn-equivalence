import Microstates.FreeConjugation

namespace Microstates.FreeTranslate
open FreeConjugation
noncomputable section
variable {G I A : Type} [Group G] [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {τ : A →ₗ[ℂ] ℂ} {D : Option I → StarSubalgebra ℂ A}
  (u : G →* A) (hm : ∀ g, u g ∈ D none) (hz : ∀ g, g ≠ 1 → τ (u g) = 0)
  {B : Option (G × I) → StarSubalgebra ℂ A}

def Head (τ : A →ₗ[ℂ] ℂ) (D : Option I → StarSubalgebra ℂ A)
    (k : Option (G × I)) (x : A) : Prop :=
  x = 0 ∨ ∃ g i z, k = some (g,i) ∧ x = u g * z ∧ Reduced τ D (some i) z

include hm hz in
theorem expand (h1 : τ 1 = 1) (hb : B none = ⊥)
    (hl : ∀ g i x, x ∈ B (some (g,i)) → τ x = 0 →
      ∃ a ∈ D (some i), τ a = 0 ∧ x = u g * a * u g⁻¹)
    {k x} (h : Reduced τ B k x) : Head u τ D k x := by
  have scalar (a : A) (ha : a ∈ B none) (ta : τ a = 0) : a = 0 := by
    rw [hb,StarSubalgebra.mem_bot] at ha
    obtain ⟨c,rfl⟩ := ha
    rw [Algebra.algebraMap_eq_smul_one,map_smul,h1,smul_eq_mul,mul_one] at ta
    rw [ta,map_zero]
  induction h with
  | @single k x hx tx =>
    rcases k with _|⟨g,i⟩
    · exact Or.inl (scalar _ hx tx)
    obtain ⟨a,ha,ta,rfl⟩ := hl g i x hx tx
    refine Or.inr ⟨g,i,a * u g⁻¹,rfl,mul_assoc _ _ _,?_⟩
    by_cases e : g⁻¹ = 1
    · rw [e,map_one,mul_one]
      exact .single ha ta
    exact .cons ha ta (by simp : some i ≠ none) (.single (hm _) (hz _ e))
  | @cons k l x y hx tx ne _ ih =>
    rcases k with _|⟨g,i⟩
    · exact Or.inl (by rw [scalar _ hx tx,zero_mul])
    rcases ih with rfl|⟨g',i',z,rfl,rfl,rz⟩
    · exact Or.inl (mul_zero _)
    obtain ⟨a,ha,ta,rfl⟩ := hl g i x hx tx
    rw [← mul_assoc _ (u g') z, mul_assoc _ (u g⁻¹), ← map_mul]
    by_cases e : g = g'
    · subst g'
      rw [inv_mul_cancel,map_one,mul_one]
      exact Or.inr ⟨g,i,a*z,rfl,mul_assoc _ _ _,.cons ha ta
        (fun eq => ne (by rw [Option.some.inj eq])) rz⟩
    have hn : g⁻¹ * g' ≠ 1 := fun he => e (inv_mul_eq_one.mp he)
    exact Or.inr ⟨g,i,a*(u (g⁻¹*g')*z),rfl,by simp only [mul_assoc],
      .cons ha ta (by simp : some i ≠ none) (.cons (hm _) (hz _ hn) (by simp) rz)⟩

include hm hz in
theorem free (hf : Free τ D) (h1 : τ 1 = 1) (hb : B none = ⊥)
    (hl : ∀ g i x, x ∈ B (some (g,i)) → τ x = 0 →
      ∃ a ∈ D (some i), τ a = 0 ∧ x = u g * a * u g⁻¹) : Free τ B := by
  intro k x hx
  rcases expand u hm hz h1 hb hl hx with rfl|⟨g,i,z,_,rfl,rz⟩
  · exact map_zero _
  by_cases e : g = 1
  · rw [e,map_one,one_mul]
    exact hf rz
  exact hf (.cons (hm g) (hz g e) (by simp) rz)

end
end Microstates.FreeTranslate
