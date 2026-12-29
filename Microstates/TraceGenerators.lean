import Microstates.FiniteCenterModels

namespace Microstates.TraceGenerators
open TracialAction OrbitInvariant CStarAbsorption
open scoped ComplexOrder
noncomputable section
variable {A B : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : FaithfulTracialState A) (ψ : FaithfulTracialState B)

def pull (e : A ≃⋆ₐ[ℂ] B) : FaithfulTracialState A where
  positiveMap := {
    toLinearMap := ψ.positiveMap.toLinearMap.comp e.toAlgEquiv.toLinearMap
    monotone' := fun _ _ h => ψ.positiveMap.monotone (OrderHomClass.mono e h) }
  normalized := by
    change ψ.positiveMap (e 1) = 1
    rw [map_one,ψ.normalized]
  faithful := by
    intro a ha
    change ψ.positiveMap (e (star a * a)) = 0 at ha
    rw [map_mul,map_star] at ha
    exact e.injective ((ψ.faithful _ ha).trans (map_zero e).symm)
  tracial := by
    intro a b
    change ψ.positiveMap (e (a*b)) = ψ.positiveMap (e (b*a))
    rw [map_mul e,map_mul e,ψ.tracial]

theorem changeTrace {n : ℕ} {X : Fin n → A} (ρ : FaithfulTracialState A)
    {C : ℝ} (hc : 0 < C)
    (h : ∀ x : A, 0 ≤ x → (ρ.positiveMap x).re ≤ C * (φ.positiveMap x).re)
    (hg : Generates φ.positiveMap X) : Generates ρ.positiveMap X := by
  intro a
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨_,⟨b,hb,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (hg a) (ε / Real.sqrt C) (by positivity)
  refine ⟨embed ρ.positiveMap b,⟨b,hb,rfl⟩,?_⟩
  rw [dist_eq_norm,← map_sub] at hd ⊢
  refine lt_of_le_of_lt ?_ ((lt_div_iff₀' (by positivity : 0 < Real.sqrt C)).mp hd)
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hc.le,TracialAction.norm_sq,TracialAction.norm_sq]
    exact h _ (star_mul_self_nonneg _)

end
end Microstates.TraceGenerators
