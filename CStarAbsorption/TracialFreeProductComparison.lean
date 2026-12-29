import CStarAbsorption.TraceModelFactors
import CStarAbsorption.FaithfulCyclicNormComparison

/-! Norm comparison with the actual model from free factor marginals. -/
namespace CStarAbsorption
open Complementation MulOpposite
open scoped TensorProduct
open scoped ComplexOrder
theorem coarseSandwich_map {A O P : Type*}
    [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [Ring O] [Algebra ℂ O] [StarRing O] [StarModule ℂ O]
    [Ring P] [Algebra ℂ P] [StarRing P] [StarModule ℂ P]
    (ρ : A →⋆ₐ[ℂ] O) (z : O) (f : O →⋆ₐ[ℂ] P) (U : CoarseTensor A) :
    f (coarseSandwich ρ z U) = coarseSandwich (f.comp ρ) (f z) U := by
  induction U using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => simp [coarseSandwich, map_mul]
  | add U V hU hV => simp only [map_add, hU, hV]

variable {B C : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Nontrivial C]

noncomputable def tracialSourceFactorMap (i : B →⋆ₐ[ℂ] C)
    (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (b : Bool) :
    (B × C(SemicircleInterval, ℂ)) →⋆ₐ[ℂ] C :=
  if b then i.comp (StarAlgHom.fst ℂ B _) else j.comp (StarAlgHom.snd ℂ B _)

theorem tracialFreeProduct_paired_norm (φ : FaithfulTracialState B)
    (τ : FaithfulTracialState C) (i : B →⋆ₐ[ℂ] C)
    (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (hi : ∀ a, τ.positiveMap (i a) = φ.positiveMap a)
    (hj : ∀ a, τ.positiveMap (j a) = semicircleIntervalComplexIntegral a)
    (hfree : FreeFactorFamily
      (fun b => (tracialSourceFactorMap i j b).range.toSubalgebra) τ.positiveMap.toLinearMap)
    (p : pairedAlgebra (tracialSourceFactorMap i j) (tracialModelFactorMap φ)) :
    ‖pairedFirst (tracialSourceFactorMap i j) (tracialModelFactorMap φ) p‖ =
      ‖pairedSecond (tracialSourceFactorMap i j) (tracialModelFactorMap φ) p‖ := by
  apply faithful_cyclic_realization_norm τ _ _ (vacuum (TraceCoordinateIndex φ))
    (vacuum_norm _) (tracialModel_paired_cyclic φ _) _ p
  intro a
  apply paired_projections_moments _ _ τ.positiveMap.toLinearMap
    (vacuumFunctionalCLM (TraceCoordinateIndex φ)).toLinearMap τ.normalized
    (vacuumFunctional_one _) _ hfree (tracialModelFactorMap_free φ)
  intro b d
  cases b
  · exact (hj d.2).trans (traceModel_semicircular_state φ d.2).symm
  · exact (hi d.1).trans (traceModelInclusion_state φ d.1).symm

noncomputable def tracialPairedCoefficient (φ : FaithfulTracialState B)
    (i : B →⋆ₐ[ℂ] C) (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) :
    B →⋆ₐ[ℂ] pairedAlgebra (tracialSourceFactorMap i j) (tracialModelFactorMap φ) :=
  (i.prod (traceModelInclusion φ)).codRestrict _ (fun a =>
    StarAlgebra.subset_adjoin ℂ _ ⟨true, (a, 0), rfl⟩)

noncomputable def tracialPairedSemicircular (φ : FaithfulTracialState B)
    (i : B →⋆ₐ[ℂ] C) (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) :
    pairedAlgebra (tracialSourceFactorMap i j) (tracialModelFactorMap φ) :=
  pairedFactorElement _ _ false (0, semicircleComplexCoordinate)

omit [PartialOrder C] [StarOrderedRing C] [Nontrivial C] in
theorem tracialPairedSandwich_first (φ : FaithfulTracialState B)
    (i : B →⋆ₐ[ℂ] C) (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (U : CoarseTensor B) :
    pairedFirst (tracialSourceFactorMap i j) (tracialModelFactorMap φ)
      (coarseSandwich (tracialPairedCoefficient φ i j) (tracialPairedSemicircular φ i j) U) =
    coarseSandwich i (j semicircleComplexCoordinate) U := by
  rw [coarseSandwich_map]
  rfl

omit [PartialOrder C] [StarOrderedRing C] [Nontrivial C] in
theorem tracialPairedSandwich_second (φ : FaithfulTracialState B)
    (i : B →⋆ₐ[ℂ] C) (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (U : CoarseTensor B) :
    pairedSecond (tracialSourceFactorMap i j) (tracialModelFactorMap φ)
      (coarseSandwich (tracialPairedCoefficient φ i j) (tracialPairedSemicircular φ i j) U) =
    traceModelGaussian φ U := by
  rw [coarseSandwich_map]
  change coarseSandwich (traceModelInclusion φ)
    (semicircularComplexCalculus (TraceCoordinateIndex φ) semicircleComplexCoordinate) U = _
  rw [semicircularComplexCalculus_coordinate]
  induction U using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    change _ = traceModelGaussian φ (a ⊗ₜ[ℂ] op (unop b))
    rw [traceModelGaussian_tmul]
    exact coarseSandwich_tmul _ _ a (unop b)
  | add U V hU hV => simp only [map_add, hU, hV]

theorem tracialFreeProduct_sandwich_norm (φ : FaithfulTracialState B)
    (τ : FaithfulTracialState C) (i : B →⋆ₐ[ℂ] C)
    (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (hi : ∀ a, τ.positiveMap (i a) = φ.positiveMap a)
    (hj : ∀ a, τ.positiveMap (j a) = semicircleIntervalComplexIntegral a)
    (hfree : FreeFactorFamily
      (fun b => (tracialSourceFactorMap i j b).range.toSubalgebra) τ.positiveMap.toLinearMap)
    (U : CoarseTensor B) :
    ‖coarseSandwich i (j semicircleComplexCoordinate) U‖ = ‖traceModelGaussian φ U‖ := by
  exact (congrArg norm (tracialPairedSandwich_first φ i j U)).symm.trans
    ((tracialFreeProduct_paired_norm φ τ i j hi hj hfree
      (coarseSandwich (tracialPairedCoefficient φ i j) (tracialPairedSemicircular φ i j) U)).trans
      (congrArg norm (tracialPairedSandwich_second φ i j U)))

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] [Nontrivial C] in
theorem tracialSourceFactorMap_range (i : B →⋆ₐ[ℂ] C)
    (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (b : Bool) :
    (tracialSourceFactorMap i j b).range.toSubalgebra =
      if b then i.range.toSubalgebra else j.range.toSubalgebra := by
  cases b
  · ext x
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨p.2, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨(0, p), rfl⟩
  · ext x
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨p.1, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨(p, 0), rfl⟩

omit [Nontrivial C] in
theorem lemma_2_3 (φ : FaithfulTracialState B)
    (τ : FaithfulTracialState C) (i : B →⋆ₐ[ℂ] C)
    (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (hi : ∀ a, τ.positiveMap (i a) = φ.positiveMap a)
    (hj : ∀ a, τ.positiveMap (j a) = semicircleIntervalComplexIntegral a)
    (hfree : FreeFactorFamily
      (fun b : Bool => if b then i.range.toSubalgebra else j.range.toSubalgebra)
      τ.positiveMap.toLinearMap)
    (U : CoarseTensor B) :
    (1 / 2 : ℝ) * intrinsicRowColumnSize φ.positiveMap.toLinearMap U ≤
      ‖coarseSandwich i (j semicircleComplexCoordinate) U‖ ∧
    ‖coarseSandwich i (j semicircleComplexCoordinate) U‖ ≤
      intrinsicRowColumnSize φ.positiveMap.toLinearMap U := by
  have h01 : (0 : C) ≠ 1 := by
    intro h
    have hn := τ.normalized
    rw [← h, map_zero] at hn
    exact zero_ne_one hn
  letI : Nontrivial C := nontrivial_of_ne 0 1 h01
  have hf : FreeFactorFamily
      (fun b => (tracialSourceFactorMap i j b).range.toSubalgebra) τ.positiveMap.toLinearMap := by
    simpa only [tracialSourceFactorMap_range] using hfree
  rw [tracialFreeProduct_sandwich_norm φ τ i j hi hj hf]
  exact ⟨traceModelGaussian_lower_bound φ U, traceModelGaussian_norm_le φ U⟩

end CStarAbsorption
