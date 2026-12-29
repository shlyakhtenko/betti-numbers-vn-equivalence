import Microstates.FamilyExtension

/-! A tracial presentation by free attachments, shared by the stage and
scalar reference algebras. -/
namespace Microstates.AttachmentModel
open CStarAbsorption
open scoped ComplexOrder
noncomputable section
variable {A B C M I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [CStarAlgebra M] [PartialOrder M]
    (γ : FaithfulTracialState C) (μ : FaithfulTracialState M)
    (p : I → C) (w : I → ℂ) (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)

def Realizes : Prop :=
  ∃ (l : C →⋆ₐ[ℂ] A) (f : I → M →ₗ[ℂ] A), FamilyExtension.Model τ l f ∧
    (∀ c, τ.positiveMap (l c) = γ.positiveMap c) ∧
    (∀ i, l (p i) = f i 1) ∧
    ∀ i x, τ.positiveMap (f i x) = w i * μ.positiveMap x

theorem compare [Fintype I] (h : Realizes γ μ p w τ) (k : Realizes γ μ p w σ) :
    ∃ θ : A ≃⋆ₐ[ℂ] B, ∀ a, σ.positiveMap (θ a) = τ.positiveMap a := by
  obtain ⟨l,f,hf,hl,hp,ht⟩ := h
  obtain ⟨r,g,hg,hr,hq,hu⟩ := k
  obtain ⟨θ,he,_⟩ := FamilyExtension.unique τ σ l r f g hf hg
    (fun c => (hl c).trans (hr c).symm) (fun i x => (ht i x).trans (hu i x).symm)
    (fun i => ⟨p i,hp i,hq i⟩)
  exact ⟨θ,he⟩

end
end Microstates.AttachmentModel
