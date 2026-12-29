import CStarAbsorption.TracialSourceDescent
import CStarAbsorption.RelativeAnalyticRadius

/-! A common analytic radius for the general source derivation. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {A C : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

theorem tracialSourceCore_star_generators (i : A →⋆ₐ[ℂ] C) (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (s : Set A)
    (hs : StarAlgebra.adjoin ℂ s = ⊤) :
    StarAlgebra.adjoin ℂ ((fun a => tracialSourceCoreEvaluation i j (extensionCoefficient A a)) '' s ∪
      {tracialSourceCoreEvaluation i j (extensionVariable A)}) = ⊤ := by
  let T := StarAlgebra.adjoin ℂ
    ((fun a => tracialSourceCoreEvaluation i j (extensionCoefficient A a)) '' s ∪
      {tracialSourceCoreEvaluation i j (extensionVariable A)})
  change T = ⊤
  have hle : StarAlgebra.adjoin ℂ s ≤
      StarSubalgebra.comap ((tracialSourceCoreEvaluation i j).comp (extensionCoefficient A)) T := by
    apply StarAlgebra.adjoin_le
    intro a ha
    exact StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨a, ha, rfl⟩)
  rw [hs] at hle
  have hcoeff (a : A) : tracialSourceCoreEvaluation i j (extensionCoefficient A a) ∈ T :=
    hle (show a ∈ (⊤ : StarSubalgebra ℂ A) from trivial)
  have hvar : tracialSourceCoreEvaluation i j (extensionVariable A) ∈ T :=
    StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl)
  have hpoly (p : Polynomial ℂ) : tracialSourceCoreEvaluation i j (extensionPolynomial A p) ∈ T := by
    rw [← extensionPolynomial_aeval_apply, ← Polynomial.aeval_algHom_apply]
    exact polynomial_aeval_mem_factor (fun _ : Unit => T.toSubalgebra) (j := ())
      _ hvar p
  have hpre : T.toSubalgebra.comap (tracialSourceCoreEvaluation i j).toAlgHom = ⊤ := by
    apply freeProduct_subalgebra_eq_top (ExtensionFactor A)
    intro b a
    cases b with
    | false => exact hcoeff a
    | true => exact hpoly a
  apply top_unique
  intro x _
  obtain ⟨a, rfl⟩ := tracialSourceCoreEvaluation_surjective i j x
  have ha : a ∈ T.toSubalgebra.comap (tracialSourceCoreEvaluation i j).toAlgHom := by
    rw [hpre]
    trivial
  exact ha

variable (τ : FaithfulTracialState C) (i : A →⋆ₐ[ℂ] C)
  (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
  (hf : FreeFactorFamily
    (fun b : Bool => if b then j.range.toSubalgebra else i.range.toSubalgebra)
    τ.positiveMap.toLinearMap)
  (hj : ∀ a, τ.positiveMap (j a) = semicircleIntervalComplexIntegral a)
  (δ : CoarseDerivation A) (ξ : A)
  (hreal : coarseDerivationIsReal A δ)
  (hconj : IsCoarseConjugateVariable A (τ.positiveMap.toLinearMap.comp i.toLinearMap) δ ξ)

theorem tracialSourceCoreDerivation_relative_commonRadius (E s : Set A) (hs : s.Finite)
    (hgen : StarAlgebra.adjoin ℂ (E ∪ s) = ⊤)
    (hfixed : ∀ a ∈ E, δ.toLinearMap a = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : TracialSourceCore i j, ∀ z : ℂ, ‖z‖ < r →
      Summable (fun k => ‖(z ^ k / (k.factorial : ℂ)) •
        (tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj : _ → _)^[k] a‖) := by
  have h01 : (0 : C) ≠ 1 := by
    intro h
    have hn := τ.normalized
    rw [← h, map_zero] at hn
    exact zero_ne_one hn
  letI : Nontrivial C := nontrivial_of_ne 0 1 h01
  let f : A → TracialSourceCore i j := fun a =>
    tracialSourceCoreEvaluation i j (extensionCoefficient A a)
  have hg : StarAlgebra.adjoin ℂ (f '' E ∪
      (f '' s ∪ {tracialSourceCoreEvaluation i j (extensionVariable A)})) = ⊤ := by
    simpa only [Set.image_union, Set.union_assoc] using
      tracialSourceCore_star_generators i j (E ∪ s) hgen
  apply relativeStarGenerated_derivation_normSeries
    (f '' E) (f '' s ∪ {tracialSourceCoreEvaluation i j (extensionVariable A)})
    ((hs.image f).union (Set.finite_singleton _)) hg
    (tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj)
    (tracialSourceCoreDerivation_leibniz τ i j hf hj δ ξ hreal hconj)
    (tracialSourceCoreDerivation_star τ i j hf hj δ ξ hreal hconj)
  rintro b ⟨a, ha, rfl⟩
  apply Subtype.ext
  change (tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj
    (tracialSourceCoreEvaluation i j (extensionCoefficient A a)) : C) = 0
  rw [tracialSourceCoreDerivation_coefficient, hfixed a ha, map_zero]

end CStarAbsorption
