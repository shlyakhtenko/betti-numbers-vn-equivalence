import CStarAbsorption.ConcreteNormCAAPFamily
import CStarAbsorption.ConcreteAbsorptionStep

/-! # Relative norm-CAAP from a family of small real derivations -/
namespace CStarAbsorption
open Complementation Filter MulOpposite
open scoped Topology TensorProduct
variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

noncomputable def representedCoefficientClosure
    (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (E : StarSubalgebra ℂ A) :
    StarSubalgebra ℂ (extensionAlgebra G) :=
  (E.map ((reducedInclusion G).comp ρ)).topologicalClosure

set_option maxHeartbeats 800000 in
theorem concreteNormCAAP_of_small_derivation_family {I : Type*}
    (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (hρ : DenseRange ρ)
    (E : StarSubalgebra ℂ A) (s : Set A) (hs : s.Finite)
    (hgen : StarAlgebra.adjoin ℂ ((E : Set A) ∪ s) = ⊤)
    (l : Filter I) [l.NeBot] (δ : I → CoarseDerivation A) (ξ : I → A)
    (hreal : ∀ i, coarseDerivationIsReal A (δ i))
    (hconj : ∀ i, IsCoarseConjugateVariable A
      ((canonicalTrace G).toLinearMap.comp ρ.toLinearMap) (δ i) (ξ i))
    (hfixed : ∀ i a, a ∈ E → (δ i).toLinearMap a = 0)
    (hsmall : ∀ a ∈ s, Tendsto (fun i => rowColumnSize G
      (coarseTensorMap ρ.toLinearMap ((δ i).toLinearMap a))) l (𝓝 0))
    (herror : Tendsto (fun i => rowColumnSize G (coarseTensorMap ρ.toLinearMap
      ((δ i).toLinearMap (ξ i) - (1 : A) ⊗ₜ[ℂ] op (1 : A)))) l (𝓝 0)) :
    RelativeNormCAAP (extensionState G) (concreteCoefficientAlgebra G)
      (representedCoefficientClosure G ρ E) := by
  choose α hα htrace hfix hmove happrox hinner using
    (fun i => concreteAbsorptionStep_exists G ρ (δ i) (ξ i) (hreal i) (hconj i) hρ
      (E : Set A) s hs hgen (hfixed i))
  apply concreteNormCAAP_of_generator_limits G ρ hρ ((E : Set A) ∪ s) hgen l α hα htrace
    (representedCoefficientClosure G ρ E) hfix _ ξ _
  · intro a ha
    rcases ha with ha | ha
    · have he (i : I) : α i (reducedInclusion G (ρ a)) = reducedInclusion G (ρ a) :=
        hfix i (subset_closure ⟨a, ha, rfl⟩)
      simpa only [he] using
        (tendsto_const_nhds : Tendsto (fun _ : I => reducedInclusion G (ρ a)) l
          (𝓝 (reducedInclusion G (ρ a))))
    · apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero (fun i => norm_nonneg _) (fun i => hmove i a)
      simpa only [mul_zero] using (hsmall a ha).const_mul (Real.pi / 2)
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun i => norm_nonneg _) happrox herror

set_option maxHeartbeats 800000 in
theorem concreteNormCAAPWithImplementation_of_small_derivation_family {I : Type*}
    (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (hρ : DenseRange ρ)
    (E : StarSubalgebra ℂ A) (s : Set A) (hs : s.Finite)
    (hgen : StarAlgebra.adjoin ℂ ((E : Set A) ∪ s) = ⊤)
    (l : Filter I) [l.NeBot] (δ : I → CoarseDerivation A) (ξ : I → A)
    (hreal : ∀ i, coarseDerivationIsReal A (δ i))
    (hconj : ∀ i, IsCoarseConjugateVariable A
      ((canonicalTrace G).toLinearMap.comp ρ.toLinearMap) (δ i) (ξ i))
    (hfixed : ∀ i a, a ∈ E → (δ i).toLinearMap a = 0)
    (hsmall : ∀ a ∈ s, Tendsto (fun i => rowColumnSize G
      (coarseTensorMap ρ.toLinearMap ((δ i).toLinearMap a))) l (𝓝 0))
    (herror : Tendsto (fun i => rowColumnSize G (coarseTensorMap ρ.toLinearMap
      ((δ i).toLinearMap (ξ i) - (1 : A) ⊗ₜ[ℂ] op (1 : A)))) l (𝓝 0))
    (J : StarSubalgebra ℂ A) (Θ : I → CoarseTensor A)
    (hΘ : ∀ i, coarseDagger A (Θ i) = -Θ i)
    (hinnerData : ∀ i a, a ∈ J → (δ i).toLinearMap a =
      coarseRight A (Θ i) a - coarseLeft A a (Θ i))
    (hΘlim : Tendsto (fun i => rowColumnSize G (coarseTensorMap ρ.toLinearMap (Θ i))) l (𝓝 0)) :
    RelativeNormCAAPWithImplementation (extensionState G) (concreteCoefficientAlgebra G)
      (representedCoefficientClosure G ρ E) (representedCoefficientClosure G ρ J) := by
  choose α hα htrace hfix hmove happrox hinner using
    (fun i => concreteAbsorptionStep_exists G ρ (δ i) (ξ i) (hreal i) (hconj i) hρ
      (E : Set A) s hs hgen (hfixed i))
  choose U hUl hUr hUb hUc hUi using
    (fun i => hinner i (Θ i) (hΘ i) (J : Set A) (hinnerData i))
  apply concreteNormCAAPWithImplementation_of_generator_limits G ρ hρ ((E : Set A) ∪ s) hgen l α hα htrace
    (representedCoefficientClosure G ρ E) (representedCoefficientClosure G ρ J) hfix _ ξ _
    U (fun i => ⟨hUl i, hUr i⟩) _ hUi
  · intro a ha
    rcases ha with ha | ha
    · have he (i : I) : α i (reducedInclusion G (ρ a)) = reducedInclusion G (ρ a) :=
        hfix i (subset_closure ⟨a, ha, rfl⟩)
      simpa only [he] using
        (tendsto_const_nhds : Tendsto (fun _ : I => reducedInclusion G (ρ a)) l
          (𝓝 (reducedInclusion G (ρ a))))
    · apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero (fun i => norm_nonneg _) (fun i => hmove i a)
      simpa only [mul_zero] using (hsmall a ha).const_mul (Real.pi / 2)
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun i => norm_nonneg _) happrox herror

  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun i => norm_nonneg _) hUc
    simpa only [mul_zero] using hΘlim.const_mul (Real.pi / 2)

end CStarAbsorption
