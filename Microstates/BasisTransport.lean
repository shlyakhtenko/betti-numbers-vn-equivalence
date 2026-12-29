import Microstates.BaseConjugacy
import Microstates.AmalgamShuffle
import Microstates.FreePartner

namespace Microstates.BasisTransport
open CStarAbsorption Complementation StageIdentification CanonicalTrace FreeBasis ImageBasis
open scoped Classical ComplexOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
variable {A B C H : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [CStarAlgebra C] [Group H]
    (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)

theorem carry (e : A ≃⋆ₐ[ℂ] B) (ht : ∀ a, σ.positiveMap (e a) = τ.positiveMap a)
    {l : C →⋆ₐ[ℂ] A} {m : C →⋆ₐ[ℂ] B} (he : ∀ c, e (l c) = m c)
    (r : H →* unitary A) (h : Presents τ l r) :
    ∃ s : H →* unitary B, Presents σ m s := by
  let J : A →⋆ₐ[ℂ] B := e
  have k := image τ σ l r J ht h
  have eq : J.comp l = m := DFunLike.ext _ _ he
  subst m
  refine ⟨push r J, k.trace,k.free,?_⟩
  intro S hl hr a ε he'
  exact k.dense S hl hr (show a ∈ J.range from e.surjective a) ε he'

abbrev F := FreeGroup ℕ
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable [PartialOrder C] [StarOrderedRing C] [FiniteDimensional ℂ C]
    (γ : FaithfulTracialState C)

def Model : Prop :=
  ∃ (l : C →⋆ₐ[ℂ] Alg F) (r : F →* unitary (Alg F)),
    (∀ c, (state F).positiveMap (l c) = γ.positiveMap c) ∧ Presents (state F) l r

set_option maxHeartbeats 1800000 in
theorem prescribed (h : Model γ) (v : C →⋆ₐ[ℂ] Alg F)
    (hv : ∀ c, (state F).positiveMap (v c) = γ.positiveMap c) :
    ∃ s : F →* unitary (Alg F), Presents (state F) v s := by
  obtain ⟨l,r,tl,hl⟩ := h
  obtain ⟨u,hu⟩ := BaseConjugacy.conjugate γ FreePartner.freeIcc l v
    (fun c => (tl c).trans (hv c).symm)
  let e := Unitary.conjStarAlgAut ℂ (Alg F) u
  have ht (a : Alg F) : (state F).positiveMap (e a) = (state F).positiveMap a := by
    change (state F).positiveMap (u.val * a * star u.val) = _
    rw [(state F).tracial,← mul_assoc,u.property.1,one_mul]
  exact carry (state F) (state F) e ht (l := l) (m := v) hu r hl

theorem factor (h : Model γ) (e : Alg F ≃⋆ₐ[ℂ] A)
    (ht : ∀ a, τ.positiveMap (e a) = (state F).positiveMap a)
    (v : C →⋆ₐ[ℂ] A) (hv : ∀ c, τ.positiveMap (v c) = γ.positiveMap c) :
    ∃ s : F →* unitary A, Presents τ v s := by
  let l := (e.symm : A →⋆ₐ[ℂ] Alg F).comp v
  have hl (c : C) : (state F).positiveMap (l c) = γ.positiveMap c := by
    rw [← ht]
    change τ.positiveMap (e (e.symm (v c))) = _
    rw [e.apply_symm_apply,hv]
  obtain ⟨s,hs⟩ := prescribed γ h l hl
  exact carry _ _ e ht (l := l) (m := v) (fun c => e.apply_symm_apply (v c)) s hs

end
end Microstates.BasisTransport
