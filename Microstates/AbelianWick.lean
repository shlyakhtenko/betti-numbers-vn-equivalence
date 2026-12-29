import Microstates.WickOutput

namespace Microstates.AbelianWick
open FreeConjugation WickChain Repack WickSpan
noncomputable section
variable {A I : Type} [CStarAlgebra A] [Fintype I] (p : I → A) (τ : A →ₗ[ℂ] ℂ)
    (s : ℕ → A)

theorem complement (P : Option Unit → StarSubalgebra ℂ A)
    (D : Option ℕ → StarSubalgebra ℂ A) (B : StarSubalgebra ℂ A)
    (u : τ 1 = 1) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hf : Free τ P) (hg : Free τ D) (hb : B ≤ P none)
    (hp : ∀ i, p i ∈ B)
    (h : Blocks p) (partition : ∑ i, p i = 1)
    (weights : ∀ b ∈ B, ∀ i, ∃ c : ℂ, p i*b = c • p i)
    (hc : ∀ i, p i*s 0 = s 0*p i) (hx : s 0 ∈ P none)
    (mom : CornerWick.Centered p τ (s 0)) (hs : ∀ n, s (n+1) ∈ P (some ()))
    (hd : ∀ n, s (n+1) ∈ D (some n)) (hw : ∀ n, Standard τ (s (n+1)))
    (sa : ∀ n, star (s n) = s n) :
    ∃ t : ℕ → A, (∀ n, star (t n) = t n) ∧ (∀ n, Standard τ (t n)) ∧
      Free τ (sides B t) ∧
      ∀ M : StarSubalgebra ℂ A, B ≤ M → ((∀ n, t n ∈ M) ↔ ∀ n, s n ∈ M) := by
  obtain ⟨law,adj,gen⟩ := AbelianShift.repack p τ s P D (B : Set A) u tr hf hg hb
    B.one_mem B.zero_mem hp h partition weights hc hx mom hs hd hw sa
  exact ⟨shift p s, adj, HigherWick.standard u B.one_mem law,
    WickOutput.free u tr adj law, fun M hm => gen M hm⟩

end
end Microstates.AbelianWick
