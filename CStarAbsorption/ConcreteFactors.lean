import CStarAbsorption.SemicircularComplexCalculus
import CStarAbsorption.PairedRealization

/-! # The two concrete factors as maps into the extension algebra -/
namespace CStarAbsorption

theorem semicircularComplexCalculus_mem_extension (G : Type*) [Group G]
    (f : C(SemicircleInterval, ℂ)) : semicircularComplexCalculus G f ∈ extensionAlgebra G := by
  have hm : semicircularComplexCalculus G f ∈ StarAlgebra.elemental ℂ (semicircularOperator G) := by
    change semicircularComplexCalculus G f ∈
      (StarAlgebra.elemental ℂ (semicircularOperator G) : Set (ListHilbert G →L[ℂ] ListHilbert G))
    rw [← semicircularComplexCalculus_range]
    exact ⟨f, rfl⟩
  exact StarSubalgebra.topologicalClosure_mono
    (StarAlgebra.adjoin_mono Set.subset_union_right) hm

noncomputable def semicircularInclusion (G : Type*) [Group G] :
    C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] extensionAlgebra G :=
  (semicircularComplexCalculus G).codRestrict (extensionAlgebra G)
    (semicircularComplexCalculus_mem_extension G)

theorem semicircularInclusion_isometry (G : Type*) [Group G] :
    Isometry (semicircularInclusion G) := by
  intro x y
  exact semicircularComplexCalculus_isometry G x y

theorem semicircularInclusion_state (G : Type*) [Group G] (f : C(SemicircleInterval, ℂ)) :
    extensionState G (semicircularInclusion G f) = semicircleIntervalComplexIntegral f :=
  semicircularComplexCalculus_vacuum G f

abbrev ModelFactor (G : Type) [Group G] : Bool → Type _
  | false => C(SemicircleInterval, ℂ)
  | true => reducedGroupAlgebra G

noncomputable abbrev modelFactorRing (G : Type) [Group G] : (b : Bool) → Ring (ModelFactor G b)
  | false => inferInstanceAs (Ring C(SemicircleInterval, ℂ))
  | true => inferInstanceAs (Ring (reducedGroupAlgebra G))
attribute [instance] modelFactorRing

noncomputable abbrev modelFactorAlgebra (G : Type) [Group G] :
    (b : Bool) → Algebra ℂ (ModelFactor G b)
  | false => inferInstanceAs (Algebra ℂ C(SemicircleInterval, ℂ))
  | true => inferInstanceAs (Algebra ℂ (reducedGroupAlgebra G))
attribute [instance] modelFactorAlgebra

noncomputable abbrev modelFactorStarRing (G : Type) [Group G] :
    (b : Bool) → StarRing (ModelFactor G b)
  | false => inferInstanceAs (StarRing C(SemicircleInterval, ℂ))
  | true => inferInstanceAs (StarRing (reducedGroupAlgebra G))
attribute [instance] modelFactorStarRing

noncomputable def modelFactorInclusion (G : Type) [Group G] (b : Bool) :
    ModelFactor G b →⋆ₐ[ℂ] extensionAlgebra G := by
  cases b
  · exact semicircularInclusion G
  · exact reducedInclusion G

noncomputable def modelFactorState (G : Type) [Group G] (b : Bool) :
    ModelFactor G b →ₗ[ℂ] ℂ := by
  cases b
  · exact semicircleIntervalComplexIntegral.toLinearMap
  · exact (canonicalTrace G).toLinearMap

theorem modelFactorInclusion_state (G : Type) [Group G] (b : Bool) (a : ModelFactor G b) :
    extensionState G (modelFactorInclusion G b a) = modelFactorState G b a := by
  cases b
  · exact semicircularInclusion_state G a
  · exact extensionState_inclusion a

theorem modelFactorInclusion_ambient_range (G : Type) [Group G] (b : Bool) :
    Set.range (fun a => (modelFactorInclusion G b a : ListHilbert G →L[ℂ] ListHilbert G)) =
      closure (polynomialFactor G b : Set (ListHilbert G →L[ℂ] ListHilbert G)) := by
  cases b
  · exact semicircularComplexCalculus_range_factor G
  · exact (group_factor_closure_eq_range G).symm

theorem modelFactorInclusion_mem_closedFactor (G : Type) [Group G] (b : Bool)
    (a : ModelFactor G b) :
    (modelFactorInclusion G b a : ListHilbert G →L[ℂ] ListHilbert G) ∈
      (polynomialFactor G b).topologicalClosure := by
  change (modelFactorInclusion G b a : ListHilbert G →L[ℂ] ListHilbert G) ∈
    closure (polynomialFactor G b : Set (ListHilbert G →L[ℂ] ListHilbert G))
  rw [← modelFactorInclusion_ambient_range]
  exact ⟨a, rfl⟩

theorem modelFactorInclusion_range (G : Type) [Group G] (b : Bool) :
    (modelFactorInclusion G b).range.toSubalgebra =
      ((polynomialFactor G b).topologicalClosure).comap (extensionAlgebra G).subtype.toAlgHom := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact modelFactorInclusion_mem_closedFactor G b a
  · intro hx
    change (x : ListHilbert G →L[ℂ] ListHilbert G) ∈
      closure (polynomialFactor G b : Set (ListHilbert G →L[ℂ] ListHilbert G)) at hx
    rw [← modelFactorInclusion_ambient_range] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, Subtype.ext ha⟩

theorem modelFactorInclusion_free (G : Type) [Group G] :
    FreeFactorFamily (fun b => (modelFactorInclusion G b).range.toSubalgebra)
      (extensionState G).toLinearMap := by
  apply freeFactorFamily_pullback (extensionAlgebra G).subtype.toAlgHom _
    (fun b => (polynomialFactor G b).topologicalClosure) (vacuumFunctionalCLM G).toLinearMap
    _ (completed_factors_free G)
  rintro b x ⟨a, rfl⟩
  exact modelFactorInclusion_mem_closedFactor G b a

noncomputable def modelGeneratedFactors (G : Type) [Group G] :
    StarSubalgebra ℂ (extensionAlgebra G) :=
  StarAlgebra.adjoin ℂ {a | ∃ b, a ∈ (modelFactorInclusion G b).range}

noncomputable def modelGeneratedRepresentation (G : Type) [Group G] :
    modelGeneratedFactors G →⋆ₐ[ℂ] (ListHilbert G →L[ℂ] ListHilbert G) :=
  (extensionAlgebra G).subtype.comp (modelGeneratedFactors G).subtype

noncomputable def modelGeneratedFactorElement (G : Type) [Group G] (b : Bool)
    (a : ModelFactor G b) : modelGeneratedFactors G :=
  ⟨modelFactorInclusion G b a, StarAlgebra.subset_adjoin ℂ _ ⟨b, ⟨a, rfl⟩⟩⟩

theorem modelGeneratedRepresentation_factor (G : Type) [Group G] (b : Bool)
    (a : ModelFactor G b) :
    modelGeneratedRepresentation G (modelGeneratedFactorElement G b a) =
      (modelFactorInclusion G b a : ListHilbert G →L[ℂ] ListHilbert G) := rfl

theorem modelGeneratedRepresentation_group (G : Type) [Group G] (g : G) :
    modelGeneratedRepresentation G (modelGeneratedFactorElement G true (regularElement g)) =
      listLeft G g := by
  rw [modelGeneratedRepresentation_factor]
  exact reducedInclusionCLM_regular g

theorem modelGeneratedRepresentation_semicircular (G : Type) [Group G] :
    modelGeneratedRepresentation G
      (modelGeneratedFactorElement G false semicircleComplexCoordinate) = semicircularOperator G := by
  rw [modelGeneratedRepresentation_factor]
  exact semicircularComplexCalculus_coordinate G

theorem modelPolynomial_le_generatedRange (G : Type) [Group G] :
    modelPolynomialAlgebra G ≤ (modelGeneratedRepresentation G).range := by
  apply StarAlgebra.adjoin_le
  rintro x (⟨g, rfl⟩ | rfl)
  · exact ⟨modelGeneratedFactorElement G true (regularElement g),
      modelGeneratedRepresentation_group G g⟩
  · exact ⟨modelGeneratedFactorElement G false semicircleComplexCoordinate,
      modelGeneratedRepresentation_semicircular G⟩

theorem modelGeneratedRepresentation_cyclic (G : Type) [Group G] :
    DenseRange (cyclicEvaluation (modelGeneratedRepresentation G).toAlgHom (vacuum G)) := by
  apply (polynomialVacuumOrbit_dense G).mono
  rintro ξ ⟨x, hx, rfl⟩
  obtain ⟨a, ha⟩ := modelPolynomial_le_generatedRange G hx
  exact ⟨a, congrArg (fun T : ListHilbert G →L[ℂ] ListHilbert G => T (vacuum G)) ha⟩

theorem modelGeneratedRepresentation_closure (G : Type) [Group G] :
    (modelGeneratedRepresentation G).range.topologicalClosure = extensionAlgebra G := by
  apply le_antisymm
  · apply StarSubalgebra.topologicalClosure_minimal
    · rintro x ⟨a, rfl⟩
      exact a.val.property
    · exact StarSubalgebra.isClosed_topologicalClosure _
  · exact StarSubalgebra.topologicalClosure_mono (modelPolynomial_le_generatedRange G)

end CStarAbsorption
