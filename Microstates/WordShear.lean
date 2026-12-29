import Microstates.FiniteCore
import Microstates.WordApproximation

namespace Microstates.WordShear
open LocalWords WordCapture CStarAbsorption FreeConjugation NormedSpace Complementation ThreeSteps
open scoped ComplexOrder
noncomputable section
variable {A C : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (τ : FaithfulTracialState A) (σ : FaithfulTracialState C)
    (i : A →⋆ₐ[ℂ] C) (hi : ∀ a, σ.positiveMap (i a) = τ.positiveMap a)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

include hi in
theorem transport (β : C ≃⋆ₐ[ℂ] C) (hβ : ∀ x, σ.positiveMap (β x) = σ.positiveMap x)
    (x y : A) : gap σ (β (i x)) (β (i y)) = gap τ x y := by
  unfold gap
  rw [← map_sub,← map_sub]
  exact (traceHilbertInclusion_norm_of_traceHom σ σ (β : C →⋆ₐ[ℂ] C) hβ _).trans
    (traceHilbertInclusion_norm_of_traceHom τ σ i hi _)

include hi in
theorem step (S : StarSubalgebra ℂ A) (u : G →* S) (hu : ∀ g, star (u g) = u g⁻¹)
    (B : Option Unit → StarSubalgebra ℂ A) (hf : Free τ.positiveMap.toLinearMap B)
    (hm : ∀ g, (u g : A) ∈ B none) (hg : ∀ g, g ≠ 1 → τ.positiveMap (u g : A) = 0)
    (hS : DenseRange S.subtype)
    (s : S) (hs : (s : A) ∈ B (some ())) (ts : τ.positiveMap (s : A) = 0)
    (sk : star s = -s) (gen : Algebra.adjoin ℂ (Set.range u ∪ {s}) = ⊤)
    {c : G → GroupHilbert G} (hc : Good c)
    (Y : Set C)
    (extend : ∀ α : A ≃⋆ₐ[ℂ] A, (∀ a, τ.positiveMap (α a) = τ.positiveMap a) →
      ∃ φ : C ≃⋆ₐ[ℂ] C, (∀ x, σ.positiveMap (φ x) = σ.positiveMap x) ∧
        (∀ a, φ (i a) = i (α a)) ∧ Set.EqOn φ id Y)
    (w : G) (β : C ≃⋆ₐ[ℂ] C) (hβ : ∀ x, σ.positiveMap (β x) = σ.positiveMap x)
    (fix : ∀ g, β (i (u g)) = i (u g)) (other : Set.EqOn β id Y)
    (shear : β (i (exp (s : A))) = i (exp (s : A)) * i (u w⁻¹)) :
    ∃ θ : C ≃⋆ₐ[ℂ] C, (∀ a, σ.positiveMap (θ a) = σ.positiveMap a) ∧
      (∀ k : K, θ (i (u (SemidirectProduct.inr k))) = i (u (SemidirectProduct.inr k))) ∧
      Set.EqOn θ id Y ∧
      (∀ g, gap σ (θ (i (u g))) (i (u g)) ≤ ‖J s‖ * ‖c g‖) ∧
      gap σ (θ (i (u w))) (i (exp (s : A))) ≤ ‖J s‖ * ‖c w - groupDelta 1‖ := by
  obtain ⟨α,t,_,hk,m,e⟩ := FiniteCore.local_flow τ S u hu B hf hm hg hS s hs ts sk gen hc
  obtain ⟨φ,tφ,hφ,oφ⟩ := extend α t
  refine ⟨φ.trans β,fun x => (hβ _).trans (tφ x),?_,?_,?_,?_⟩
  · intro k
    change β (φ _) = _
    rw [hφ,hk,fix]
  · intro x hx
    change β (φ x) = x
    rw [oφ hx,id_eq,other hx,id_eq]
  · intro g
    have h := transport τ σ i hi β hβ (α (u g)) (u g)
    rw [fix,← hφ] at h
    exact h.trans_le (m g)
  · have h := transport τ σ i hi β hβ (α (u w)) (exp (s : A) * u w)
    rw [← hφ,map_mul i,map_mul β,shear,fix,mul_assoc,← map_mul i] at h
    have one : (u w⁻¹ : A) * u w = 1 :=
      congrArg Subtype.val (show u w⁻¹ * u w = 1 by rw [← map_mul,inv_mul_cancel,map_one])
    rw [one,map_one,mul_one] at h
    exact h.trans_le (e w)

end
end Microstates.WordShear
