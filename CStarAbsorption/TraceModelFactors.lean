import CStarAbsorption.TraceModelFreeness
import CStarAbsorption.TraceModelCyclicity
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! The actual coefficient and continuous semicircular factors of the tracial model. -/
namespace CStarAbsorption
open Complementation
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

noncomputable def tracialModelFactorMap (φ : FaithfulTracialState B) (b : Bool) :
    (B × C(SemicircleInterval, ℂ)) →⋆ₐ[ℂ]
      (ListHilbert (TraceCoordinateIndex φ) →L[ℂ] ListHilbert (TraceCoordinateIndex φ)) := by
  cases b
  · exact (semicircularComplexCalculus (TraceCoordinateIndex φ)).comp (StarAlgHom.snd ℂ B _)
  · exact (traceModelInclusion φ).comp (StarAlgHom.fst ℂ B _)

theorem tracialModelFactorMap_range (φ : FaithfulTracialState B) (b : Bool) :
    (tracialModelFactorMap φ b).range.toSubalgebra = traceModelFactor φ b := by
  cases b
  · ext x
    have hr : Set.range (tracialModelFactorMap φ false) =
        Set.range (semicircularComplexCalculus (TraceCoordinateIndex φ)) := by
      ext y
      constructor
      · rintro ⟨p, rfl⟩; exact ⟨p.2, rfl⟩
      · rintro ⟨p, rfl⟩; exact ⟨(0, p), rfl⟩
    change x ∈ Set.range (tracialModelFactorMap φ false) ↔
      x ∈ closure (headPolynomialFactor (TraceCoordinateIndex φ) false : Set _)
    rw [hr, semicircularComplexCalculus_range, head_semicircular_factor_closure]
    rfl
  · ext x
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨p.1, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨(p, 0), rfl⟩

theorem tracialModelFactorMap_free (φ : FaithfulTracialState B) :
    FreeFactorFamily (fun b => (tracialModelFactorMap φ b).range.toSubalgebra)
      (vacuumFunctionalCLM (TraceCoordinateIndex φ)).toLinearMap := by
  simpa only [tracialModelFactorMap_range] using traceModel_factors_free φ

variable {C : Type*} [Ring C] [Algebra ℂ C] [StarRing C] [StarModule ℂ C]

theorem tracialModel_polynomial_le_paired (φ : FaithfulTracialState B)
    (f : ∀ _b : Bool, (B × C(SemicircleInterval, ℂ)) →⋆ₐ[ℂ] C) :
    traceModelPolynomialAlgebra φ ≤ (pairedSecond f (tracialModelFactorMap φ)).range := by
  rw [pairedSecond_range]
  change StarAlgebra.adjoin ℂ _ ≤ _
  apply StarAlgebra.adjoin_le
  intro x hx
  rcases hx with ⟨a, rfl⟩ | hx
  · exact StarAlgebra.subset_adjoin ℂ _ ⟨true, (a, 0), rfl⟩
  · have hx' : x = semicircularOperator (TraceCoordinateIndex φ) := hx
    subst x
    exact StarAlgebra.subset_adjoin ℂ _
      ⟨false, (0, semicircleComplexCoordinate), semicircularComplexCalculus_coordinate _⟩

theorem tracialModel_paired_cyclic (φ : FaithfulTracialState B)
    (f : ∀ _b : Bool, (B × C(SemicircleInterval, ℂ)) →⋆ₐ[ℂ] C) :
    DenseRange (cyclicEvaluation (pairedSecond f (tracialModelFactorMap φ)).toAlgHom
      (vacuum (TraceCoordinateIndex φ))) := by
  apply (traceModelVacuumOrbit_dense φ).mono
  rintro ξ ⟨T, hT, rfl⟩
  have hm : T ∈ (pairedSecond f (tracialModelFactorMap φ)).range :=
    tracialModel_polynomial_le_paired φ f hT
  change ∃ p, pairedSecond f (tracialModelFactorMap φ) p = T at hm
  obtain ⟨p, hp⟩ := hm
  refine ⟨p, ?_⟩
  change (pairedSecond f (tracialModelFactorMap φ) p) (vacuum _) = T (vacuum _)
  rw [hp]

end CStarAbsorption
