import Microstates.ConjugateNorm

namespace Microstates.WordMovement
open CStarAbsorption FreeConjugation WordFlow CocycleDerivative RealCocycle Complementation
    NormedSpace
open scoped ComplexOrder
noncomputable section
variable {G A : Type*} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

/-- Both comparisons use the same time-one automorphism. -/
theorem move (u : G →* A) (hu : ∀ g, star (u g) = u g⁻¹)
    (B : Option Unit → StarSubalgebra ℂ A) (hf : Free τ.positiveMap.toLinearMap B)
    (hm : ∀ g, u g ∈ B none) (hg : ∀ g, g ≠ 1 → τ.positiveMap (u g) = 0)
    (S : StarSubalgebra ℂ A) (hS : DenseRange S.subtype)
    (hfg : ∃ t : Set S, t.Finite ∧ Algebra.adjoin ℂ t = ⊤)
    (s : S) (hs : (s : A) ∈ B (some ())) (ts : τ.positiveMap (s : A) = 0)
    (sk : (s : A) ∈ skewAdjoint A) (hU : ∀ g, u g ∈ S)
    (c : G → GroupHilbert G) (hc : ∀ g, finite (c g))
    (d : S →ₗ[ℂ] S) (hd : ∀ a b, d (a * b) = a * d b + d a * b)
    (hstar : ∀ a, d (star a) = star (d a))
    (htrace : ∀ a, τ.positiveMap (d a : A) = 0)
    (ds : d s = 0) (du : ∀ g, (d ⟨u g,hU g⟩ : A) = D u (s : A) c g) :
    ∃ θ : A ≃⋆ₐ[ℂ] A, (∀ a, τ.positiveMap (θ a) = τ.positiveMap a) ∧
      (∀ x : S, d x = 0 → θ x = x) ∧ (∀ g, c g = 0 → θ (u g) = u g) ∧
      (∀ g, ‖J (θ (u g) - u g)‖ ≤ ‖J s‖ * ‖c g‖) ∧
      ∀ g, ‖J (θ (u g) - exp (s : A) * u g)‖ ≤ ‖J s‖ * ‖c g - groupDelta 1‖ := by
  obtain ⟨θ,ht,fix,est⟩ := integrate τ S hS d hd hstar htrace hfg
  refine ⟨θ,ht,fix,?_,?_,?_⟩
  · intro g hz
    apply fix ⟨u g,hU g⟩
    apply Subtype.ext
    change (d ⟨u g,hU g⟩ : A) = 0
    rw [du,D,hz,expansion u (s : A) RealCocycle.zero]
    simp [show ∀ k, (0 : GroupHilbert G) k = 0 from fun _ => rfl]
  · intro g
    have h := est ⟨u g,hU g⟩ 0 (map_zero d) (zero_mem _)
    change ‖inclusion τ (θ (u g) - exp (0 : A) * u g)‖ ≤
      ‖inclusion τ ((d ⟨u g,hU g⟩ : A) - 0 * u g)‖ at h
    rw [exp_zero,one_mul,zero_mul,sub_zero,du,D] at h
    exact h.trans_eq (ConjugateNorm.norm τ u hu B hf hm hg hs ts (hc g) g)
  · intro g
    have h := est ⟨u g,hU g⟩ s ds sk
    rw [du,D] at h
    exact h.trans_eq (ConjugateNorm.error τ u hu B hf hm hg hs ts (hc g) g)

end
end Microstates.WordMovement
