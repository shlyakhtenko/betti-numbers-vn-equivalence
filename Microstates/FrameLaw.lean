import Microstates.JetWick

namespace Microstates.FrameLaw
open CutJet CutCovariance JetRepack JetUnion FreeConjugation WickChain
noncomputable section
variable {A : Type} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ} {B : Set A}
  {s : ℕ → A} {D : Option ℕ → StarSubalgebra ℂ A}

def shifted (s : ℕ → A) : ℕ → A := fun n => Nat.casesOn n 0 s

theorem shift {x d} (j : Jet B s (scalar τ) x d) :
    ∃ e, Jet B (part color (shifted s) true) (scalar τ) x e ∧ ∀ n, e (n+1) = d n := by
  induction j with
  | base h => exact ⟨_,.base h,fun _ => rfl⟩
  | letter m =>
    refine ⟨_,.letter (m+1),?_⟩
    intro n
    funext a b
    simp [atom,scalar]
  | add _ _ a b =>
    obtain ⟨_,u,h⟩ := a
    obtain ⟨_,v,k⟩ := b
    exact ⟨_,.add u v,fun n => by simp only [Pi.add_apply,h,k]⟩
  | sub _ _ a b =>
    obtain ⟨_,u,h⟩ := a
    obtain ⟨_,v,k⟩ := b
    exact ⟨_,.sub u v,fun n => by simp only [Pi.sub_apply,h,k]⟩
  | smul c _ a =>
    obtain ⟨_,u,h⟩ := a
    exact ⟨_,.smul c u,fun n => by simp only [Pi.smul_apply,h]⟩
  | mul _ _ a b =>
    obtain ⟨_,u,h⟩ := a
    obtain ⟨_,v,k⟩ := b
    exact ⟨_,.mul u v,fun n => by funext a b; simp only [prod,h,k]⟩

theorem law (h1 : τ 1 = 1) (hf : Free τ D) (hb : B ⊆ D none)
    (hs : ∀ k, s k ∈ D (some k)) (hw : ∀ k, Standard τ (s k)) :
    Law τ B s (scalar τ) := by
  intro x d jet n
  obtain ⟨e,j,eq⟩ := shift jet
  rw [← eq n]
  exact JetWick.allCuts (s := shifted s) h1 hf hb hs hw (fun _ _ _ => rfl) j n

end
end Microstates.FrameLaw
