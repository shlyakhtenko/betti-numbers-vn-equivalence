import Microstates.WickBasis

namespace Microstates.AbelianBasis
open CStarAbsorption FreeConjugation WickChain Repack MomentClosure
open scoped ComplexOrder
noncomputable section
variable {A C I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    [CStarAlgebra C] [Fintype I] (p : I → A) (τ : FaithfulTracialState A)
    (l : C →⋆ₐ[ℂ] A) (s : ℕ → A)
local notation "t" => τ.positiveMap.toLinearMap

theorem complement (P : Option Unit → StarSubalgebra ℂ A)
    (D : Option ℕ → StarSubalgebra ℂ A)
    (hf : Free t P) (hg : Free t D) (hb : l.range ≤ P none)
    (hp : ∀ i, p i ∈ l.range)
    (h : Blocks p) (partition : ∑ i, p i = 1)
    (weights : ∀ b ∈ l.range, ∀ i, ∃ c : ℂ, p i*b = c • p i)
    (hc : ∀ i, p i*s 0 = s 0*p i) (hx : s 0 ∈ P none)
    (mom : CornerWick.Centered p t (s 0)) (hs : ∀ n, s (n+1) ∈ P (some ()))
    (hd : ∀ n, s (n+1) ∈ D (some n)) (hw : ∀ n, Standard t (s (n+1)))
    (sa : ∀ n, star (s n) = s n)
    (gen : ∀ M : StarSubalgebra ℂ A, l.range ≤ M → (∀ i, s i ∈ M) →
      ∀ x : A, x ∈ close τ M) :
    ∃ r : FreeGroup ℕ →* unitary A, FreeBasis.Presents τ l r := by
  obtain ⟨v,adj,law,free,eq⟩ := AbelianWick.complement p t s P D l.range τ.normalized
    τ.tracial hf hg hb hp h partition weights hc hx mom hs hd hw sa
  apply WickBasis.exists_group τ l v adj law free
  intro M hm hv
  exact gen M hm ((eq M hm).mp hv)

end
end Microstates.AbelianBasis
