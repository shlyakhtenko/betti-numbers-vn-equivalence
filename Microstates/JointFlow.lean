import Microstates.FiniteCore

namespace Microstates.JointFlow
open LocalWords WordCapture CStarAbsorption FreeConjugation NormedSpace Complementation
open scoped ComplexOrder
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (S : StarSubalgebra ℂ A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem flow (u : G →* S) (hu : ∀ g, star (u g) = u g⁻¹)
    (B : Option Unit → StarSubalgebra ℂ A) (hf : Free τ.positiveMap.toLinearMap B)
    (hm : ∀ g, (u g : A) ∈ B none) (hg : ∀ g, g ≠ 1 → τ.positiveMap (u g : A) = 0)
    (hS : DenseRange S.subtype)
    (s : Fin 3 → S) (hs : ∀ i, (s i : A) ∈ B (some ()))
    (ts : ∀ i, τ.positiveMap (s i : A) = 0) (sk : ∀ i, star (s i) = -s i)
    (gen : Algebra.adjoin ℂ (Set.range u ∪ Set.range s) = ⊤)
    {c : G → GroupHilbert G} (hc : Good c) (j : Fin 3) :
    ∃ θ : A ≃⋆ₐ[ℂ] A, (∀ a, τ.positiveMap (θ a) = τ.positiveMap a) ∧
      (∀ i, θ (exp (s i : A)) = exp (s i : A)) ∧
      (∀ k : K, θ (u (SemidirectProduct.inr k)) = u (SemidirectProduct.inr k)) ∧
      (∀ g, ‖J (θ (u g) - u g)‖ ≤ ‖J (s j)‖ * ‖c g‖) ∧
      ∀ g, ‖J (θ (u g) - exp (s j : A) * u g)‖ ≤ ‖J (s j)‖ * ‖c g - groupDelta 1‖ := by
  let V := (B (some ())).comap S.subtype
  have h : Algebra.adjoin ℂ (Set.range u ∪ (V : Set S)) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply Algebra.adjoin_mono
    apply Set.union_subset_union_right
    rintro _ ⟨i,rfl⟩
    exact hs i
  obtain ⟨θ,ht,hθ,hk,h₁,h₂⟩ := CocycleFlow.flow τ S u hu B hf hm hg hS
    (FiniteCore.generators (StageFinite.fg family) u _ (Set.finite_range s) gen)
    (s j) (hs j) (ts j) (sk j) V (fun _ h => h) (hs j) h hc.cocycle hc.supported hc.real
  refine ⟨θ,ht,?_,fun k => hk _ (hc.base k),h₁,h₂⟩
  intro i
  have e : θ (s i) = s i := hθ (s i) (hs i)
  rw [map_exp_of_mem_ball (𝕂 := ℂ) θ (StarAlgEquiv.isometry θ).continuous (s i : A)
    ((expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _),e]

end
end Microstates.JointFlow
