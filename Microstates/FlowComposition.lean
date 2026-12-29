import Microstates.JointFlow
import Microstates.WordAssembly

namespace Microstates.FlowComposition
open CStarAbsorption Complementation LocalWords WordCapture FreeConjugation NormedSpace ThreeSteps
open scoped ComplexOrder
noncomputable section
variable {A M : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    (τ : FaithfulTracialState A) (S : StarSubalgebra ℂ A) (σ : FaithfulTracialState M)
    (i : A →⋆ₐ[ℂ] M) (hi : ∀ a, σ.positiveMap (i a) = τ.positiveMap a)
    (old : G → M) (new : Fin 3 → M)
    (inv : ∀ w, old w⁻¹ * old w = 1)
    (extend : ∀ α : A ≃⋆ₐ[ℂ] A, (∀ a, τ.positiveMap (α a) = τ.positiveMap a) →
      ∃ φ : M ≃⋆ₐ[ℂ] M, (∀ x, σ.positiveMap (φ x) = σ.positiveMap x) ∧ ∀ a, φ (i a) = i (α a))
    (shear : ∀ j w, ∃ β : M ≃⋆ₐ[ℂ] M, (∀ x, σ.positiveMap (β x) = σ.positiveMap x) ∧
      (∀ g, β (old g) = old g) ∧ (∀ l, l ≠ j → β (new l) = new l) ∧
        β (new j) = new j * old w⁻¹)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

include hi inv extend shear in
theorem combine (u : G →* S) (hu : ∀ g, star (u g) = u g⁻¹)
    (B : Option Unit → StarSubalgebra ℂ A) (hf : Free τ.positiveMap.toLinearMap B)
    (hm : ∀ g, (u g : A) ∈ B none) (hg : ∀ g, g ≠ 1 → τ.positiveMap (u g : A) = 0)
    (hS : DenseRange S.subtype)
    (s : Fin 3 → S) (hs : ∀ j, (s j : A) ∈ B (some ()))
    (ts : ∀ j, τ.positiveMap (s j : A) = 0) (sk : ∀ j, star (s j) = -s j)
    (gen : Algebra.adjoin ℂ (Set.range u ∪ Set.range s) = ⊤)
    (ho : ∀ g, i (u g) = old g) (hn : ∀ j, i (exp (s j : A)) = new j)
    {c : G → GroupHilbert G} (hc : Good c) (j : Fin 3) (w : G) :
    ∃ θ : M ≃⋆ₐ[ℂ] M, (∀ a, σ.positiveMap (θ a) = σ.positiveMap a) ∧
      (∀ k : K, θ (old (SemidirectProduct.inr k)) = old (SemidirectProduct.inr k)) ∧
      (∀ l, j < l → θ (new l) = new l) ∧
      (∀ g, gap σ (θ (old g)) (old g) ≤ ‖J (s j)‖ * ‖c g‖) ∧
      gap σ (θ (old w)) (new j) ≤ ‖J (s j)‖ * ‖c w - groupDelta 1‖ := by
  obtain ⟨α,t,fix,hk,m,e⟩ := JointFlow.flow τ S u hu B hf hm hg hS s hs ts sk gen hc j
  obtain ⟨φ,tφ,hφ⟩ := extend α t
  obtain ⟨β,tβ,b,k,d⟩ := shear j w
  refine ⟨φ.trans β,fun x => (tβ _).trans (tφ x),?_,?_,?_,?_⟩
  · intro a
    change β (φ (old (SemidirectProduct.inr a))) = _
    rw [← ho,hφ,hk,ho,b]
  · intro l h
    change β (φ (new l)) = _
    rw [← hn,hφ,fix,hn,k l h.ne']
  · intro g
    have h := WordShear.transport τ σ i hi β tβ (α (u g)) (u g)
    rw [← hφ,ho,b] at h
    exact h.trans_le (m g)
  · have h := WordShear.transport τ σ i hi β tβ (α (u w)) (exp (s j : A) * u w)
    rw [← hφ,map_mul i,hn,ho,map_mul β,d,b,mul_assoc,inv,mul_one] at h
    exact h.trans_le (e w)

end
end Microstates.FlowComposition
