import CStarAbsorption.TracialSourceMoments
import CStarAbsorption.ConcreteDivergence

/-! Zero divergence in the given general faithfully tracial free product. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {A C : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

noncomputable def tracialSourceEvaluation (i : A →⋆ₐ[ℂ] C)
    (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) : AlgebraicExtension A →⋆ₐ[ℂ] C :=
  extensionEvaluation i (j semicircleComplexCoordinate) (tracialSourceSemicircular_star j)

noncomputable def tracialSourceFunctional (τ : FaithfulTracialState C)
    (i : A →⋆ₐ[ℂ] C) (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) :
    AlgebraicExtension A →ₗ[ℂ] ℂ :=
  τ.positiveMap.toLinearMap.comp (tracialSourceEvaluation i j).toLinearMap

theorem tracialSourceEvaluation_mem_factor (i : A →⋆ₐ[ℂ] C)
    (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (b : Bool) (a : AlgebraicExtension A) (ha : a ∈ extensionFactorRange A b) :
    tracialSourceEvaluation i j a ∈
      (if b then j.range.toSubalgebra else i.range.toSubalgebra) := by
  cases b with
  | false =>
    obtain ⟨a, rfl⟩ := ha
    exact ⟨a, (extensionEvaluation_coefficient i _ _ a).symm⟩
  | true =>
    obtain ⟨p, rfl⟩ := ha
    change extensionEvaluation i _ _ (extensionPolynomial A p) ∈ _
    rw [extensionEvaluation_polynomial]
    exact polynomial_aeval_mem_factor (fun _ : Bool => j.range.toSubalgebra) (j := true)
      (j semicircleComplexCoordinate) ⟨semicircleComplexCoordinate, rfl⟩ p

theorem tracialSourceFunctional_free (τ : FaithfulTracialState C)
    (i : A →⋆ₐ[ℂ] C) (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (hf : FreeFactorFamily
      (fun b : Bool => if b then j.range.toSubalgebra else i.range.toSubalgebra)
      τ.positiveMap.toLinearMap) :
    FreeFactorFamily (extensionFactorRange A) (tracialSourceFunctional τ i j) :=
  freeFactorFamily_pullback (tracialSourceEvaluation i j).toAlgHom _ _
    τ.positiveMap.toLinearMap (tracialSourceEvaluation_mem_factor i j) hf

theorem tracialSourceFunctional_power (τ : FaithfulTracialState C)
    (i : A →⋆ₐ[ℂ] C) (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (n : ℕ) :
    tracialSourceFunctional τ i j (extensionVariable A ^ n) =
      τ.positiveMap ((j semicircleComplexCoordinate) ^ n) := by
  change τ.positiveMap (extensionEvaluation i _ _ (extensionVariable A ^ n)) = _
  rw [map_pow, extensionEvaluation_variable]

theorem tracialSource_zero_divergence (τ : FaithfulTracialState C)
    (i : A →⋆ₐ[ℂ] C) (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (hf : FreeFactorFamily
      (fun b : Bool => if b then j.range.toSubalgebra else i.range.toSubalgebra)
      τ.positiveMap.toLinearMap)
    (hj : ∀ a, τ.positiveMap (j a) = semicircleIntervalComplexIntegral a)
    (δ : CoarseDerivation A) (ξ : A)
    (hξ : IsCoarseConjugateVariable A (τ.positiveMap.toLinearMap.comp i.toLinearMap) δ ξ)
    (x : AlgebraicExtension A) :
    tracialSourceFunctional τ i j (extensionDerivation A δ ξ x) = 0 := by
  apply abstractExtension_zero_divergence A (tracialSourceFunctional τ i j)
    (tracialSourceFunctional_free τ i j hf) ?_ ?_ δ ξ ?_ ?_ ?_ x
  · change τ.positiveMap (tracialSourceEvaluation i j 1) = 1
    rw [map_one, τ.normalized]
  · intro a b
    change τ.positiveMap (tracialSourceEvaluation i j (a * b)) =
      τ.positiveMap (tracialSourceEvaluation i j (b * a))
    simp only [map_mul]
    exact τ.tracial _ _
  · have h := tracialSourceFunctional_power τ i j 1
    simpa only [pow_one, tracialSourceSemicircular_zero τ j hj] using h
  · intro n
    simpa only [tracialSourceFunctional_power] using tracialSourceSemicircular_recurrence τ j hj n
  · have he : (tracialSourceFunctional τ i j).comp (extensionCoefficient A).toLinearMap =
        τ.positiveMap.toLinearMap.comp i.toLinearMap := by
      ext a
      change τ.positiveMap (extensionEvaluation i _ _ (extensionCoefficient A a)) = _
      rw [extensionEvaluation_coefficient]
      rfl
    rwa [he]

end CStarAbsorption
