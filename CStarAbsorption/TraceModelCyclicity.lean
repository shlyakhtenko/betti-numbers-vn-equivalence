import CStarAbsorption.TraceModelFreeness

/-! Cyclicity of the faithful tracial list model. -/
namespace CStarAbsorption
open Complementation

noncomputable def traceModelPolynomialAlgebra {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (φ : FaithfulTracialState B) :
    StarSubalgebra ℂ (ListHilbert (TraceCoordinateIndex φ) →L[ℂ]
      ListHilbert (TraceCoordinateIndex φ)) :=
  StarAlgebra.adjoin ℂ (Set.range (traceModelInclusion φ) ∪
    {semicircularOperator (TraceCoordinateIndex φ)})

theorem algebraVacuumOrbit_closure_apply {I : Type*} [One I]
    (A : StarSubalgebra ℂ (ListHilbert I →L[ℂ] ListHilbert I))
    {T : ListHilbert I →L[ℂ] ListHilbert I} (hT : T ∈ A)
    {ξ : ListHilbert I} (hξ : ξ ∈ (algebraVacuumOrbit A).topologicalClosure) :
    T ξ ∈ (algebraVacuumOrbit A).topologicalClosure :=
  (show Set.MapsTo T (algebraVacuumOrbit A : Set _) (algebraVacuumOrbit A : Set _) from
    fun _ hx => algebraVacuumOrbit_apply A hT hx).closure T.continuous hξ

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

noncomputable def traceModelCyclicSpace (φ : FaithfulTracialState B) :
    Submodule ℂ (ListHilbert (TraceCoordinateIndex φ)) :=
  (algebraVacuumOrbit (traceModelPolynomialAlgebra φ)).topologicalClosure

theorem traceModelInclusion_mem_polynomial (φ : FaithfulTracialState B) (a : B) :
    traceModelInclusion φ a ∈ traceModelPolynomialAlgebra φ :=
  StarAlgebra.subset_adjoin ℂ _ (Set.mem_union_left _ (Set.mem_range_self a))

theorem traceModelSemicircular_mem_polynomial (φ : FaithfulTracialState B) :
    semicircularOperator (TraceCoordinateIndex φ) ∈ traceModelPolynomialAlgebra φ :=
  StarAlgebra.subset_adjoin ℂ _ (Set.mem_union_right _ (Set.mem_singleton _))

theorem traceModel_tail_mem_of_coefficients (φ : FaithfulTracialState B)
    (t : List (TraceCoordinateIndex φ))
    (h : ∀ a : B, tailEmbedding (TraceCoordinateIndex φ) t
      (traceCoordinateRepresentation φ a (groupDelta 1)) ∈ traceModelCyclicSpace φ)
    (ξ : GroupHilbert (TraceCoordinateIndex φ)) :
    tailEmbedding (TraceCoordinateIndex φ) t ξ ∈ traceModelCyclicSpace φ := by
  refine (traceCoordinateRepresentation_cyclic φ).induction_on ξ ?_ h
  exact (algebraVacuumOrbit (traceModelPolynomialAlgebra φ)).isClosed_topologicalClosure.preimage
    (tailEmbedding (TraceCoordinateIndex φ) t).continuous

theorem head_creation_delta_tail {I : Type*} [One I]
    (T : GroupHilbert I →L[ℂ] GroupHilbert I) (g : I) (t : List I) :
    headAmplification T (creation I (groupDelta (g, t))) =
      tailEmbedding I (g :: t) (T (groupDelta 1)) :=
  (congrArg (headAmplification T) (creation_delta (g, t))).trans
    ((congrArg (headAmplification T) (tailEmbedding_delta (g :: t) (1 : I)).symm).trans
      (headAmplification_tailEmbedding T (g :: t) (groupDelta 1)))

theorem traceModel_basis_and_annihilation_mem (φ : FaithfulTracialState B)
    (t : List (TraceCoordinateIndex φ)) (g : TraceCoordinateIndex φ) :
    groupDelta (g, t) ∈ traceModelCyclicSpace φ ∧
      star (creation (TraceCoordinateIndex φ)) (groupDelta (g, t)) ∈
        traceModelCyclicSpace φ := by
  induction t generalizing g with
  | nil =>
    constructor
    · have h (a : B) := algebraVacuumOrbit_closure_apply (traceModelPolynomialAlgebra φ)
        (traceModelInclusion_mem_polynomial φ a)
        (Submodule.le_topologicalClosure _ (vacuum_mem_algebraVacuumOrbit _))
      have hc (a : B) : tailEmbedding (TraceCoordinateIndex φ) []
          (traceCoordinateRepresentation φ a (groupDelta 1)) ∈ traceModelCyclicSpace φ := by
        have ha := h a
        change headAmplification (traceCoordinateRepresentation φ a)
          (vacuum (TraceCoordinateIndex φ)) ∈ traceModelCyclicSpace φ at ha
        rwa [pointed_head_vacuum] at ha
      simpa only [tailEmbedding_delta] using
        traceModel_tail_mem_of_coefficients φ [] hc (groupDelta g)
    · rw [annihilation_singleton]
      exact Submodule.zero_mem _
  | cons k t ih =>
    have hcre : creation (TraceCoordinateIndex φ) (groupDelta (k, t)) ∈
        traceModelCyclicSpace φ := by
      have hs := algebraVacuumOrbit_closure_apply (traceModelPolynomialAlgebra φ)
        (traceModelSemicircular_mem_polynomial φ) (ih k).1
      simpa only [semicircularOperator, ContinuousLinearMap.add_apply, add_sub_cancel_right]
        using (traceModelCyclicSpace φ).sub_mem hs (ih k).2
    constructor
    · have hc (a : B) : tailEmbedding (TraceCoordinateIndex φ) (k :: t)
          (traceCoordinateRepresentation φ a (groupDelta 1)) ∈ traceModelCyclicSpace φ := by
        have ha := algebraVacuumOrbit_closure_apply (traceModelPolynomialAlgebra φ)
          (traceModelInclusion_mem_polynomial φ a) hcre
        change headAmplification (traceCoordinateRepresentation φ a)
          (creation (TraceCoordinateIndex φ) (groupDelta (k, t))) ∈
            traceModelCyclicSpace φ at ha
        rwa [head_creation_delta_tail] at ha
      simpa only [tailEmbedding_delta] using
        traceModel_tail_mem_of_coefficients φ (k :: t) hc (groupDelta g)
    · by_cases hg : g = 1
      · subst g
        rw [annihilation_identity_head]
        exact (ih k).1
      · rw [annihilation_nonidentity g hg]
        exact Submodule.zero_mem _

theorem traceModelCyclicSpace_eq_top (φ : FaithfulTracialState B) :
    traceModelCyclicSpace φ = ⊤ := by
  apply top_unique
  rw [← groupDelta_dense_span (ListWord (TraceCoordinateIndex φ))]
  exact Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr (by
      rintro _ ⟨⟨g, t⟩, rfl⟩
      exact (traceModel_basis_and_annihilation_mem φ t g).1))
    (Submodule.isClosed_topologicalClosure _)

theorem traceModelVacuumOrbit_dense (φ : FaithfulTracialState B) :
    Dense (algebraVacuumOrbit (traceModelPolynomialAlgebra φ) :
      Set (ListHilbert (TraceCoordinateIndex φ))) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr (traceModelCyclicSpace_eq_top φ)

theorem traceModelPolynomial_cyclic (φ : FaithfulTracialState B) :
    DenseRange (cyclicEvaluation (traceModelPolynomialAlgebra φ).subtype.toAlgHom
      (vacuum (TraceCoordinateIndex φ))) := by
  apply (traceModelVacuumOrbit_dense φ).mono
  rintro ξ ⟨T, hT, rfl⟩
  exact ⟨⟨T, hT⟩, rfl⟩

theorem traceModelClosure_cyclic (φ : FaithfulTracialState B) :
    DenseRange (cyclicEvaluation (traceModelPolynomialAlgebra φ).topologicalClosure.subtype.toAlgHom
      (vacuum (TraceCoordinateIndex φ))) := by
  apply (traceModelVacuumOrbit_dense φ).mono
  rintro ξ ⟨T, hT, rfl⟩
  exact ⟨⟨T, (traceModelPolynomialAlgebra φ).le_topologicalClosure hT⟩, rfl⟩

end CStarAbsorption
