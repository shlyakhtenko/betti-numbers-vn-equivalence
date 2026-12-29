import CStarAbsorption.StandardHaarRecovery
import CStarAbsorption.FaithfulGNSAAP
import CStarAbsorption.BicommutantVectorApproximation

/-! The actual Haar family generates the full trace-GNS von Neumann algebra. -/
namespace CStarAbsorption
open scoped ComplexOrder CStarAlgebra
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

noncomputable def semicircleHaarFamilyAlgebra {J : Type*} (ψ : FaithfulTracialState C)
    (B : StarSubalgebra ℂ C) (X : J → C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j)) :
    StarSubalgebra ℂ C :=
  StarAlgebra.adjoin ℂ ((B : Set C) ∪ Set.range
    (fun j => (standardSemicircleHaarUnitary ψ (X j) (hx j) : C)))

theorem coefficient_le_semicircleHaarFamilyAlgebra {J : Type*} (ψ : FaithfulTracialState C)
    (B : StarSubalgebra ℂ C) (X : J → C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j)) :
    B ≤ semicircleHaarFamilyAlgebra ψ B X hx :=
  fun _ ha => StarAlgebra.subset_adjoin ℂ _ (Or.inl ha)

theorem haarUnitary_mem_semicircleHaarFamilyAlgebra {J : Type*} (ψ : FaithfulTracialState C)
    (B : StarSubalgebra ℂ C) (X : J → C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j)) (j : J) :
    (standardSemicircleHaarUnitary ψ (X j) (hx j) : C) ∈
      semicircleHaarFamilyAlgebra ψ B X hx :=
  StarAlgebra.subset_adjoin ℂ _ (Or.inr (Set.mem_range_self j))

theorem semicircular_mem_haarFamily_bicommutant {J : Type*} (ψ : FaithfulTracialState C)
    (B : StarSubalgebra ℂ C) (X : J → C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j)) (j : J) :
    traceHilbertRepresentation ψ (X j) ∈ operatorBicommutant
      ((semicircleHaarFamilyAlgebra ψ B X hx).map (traceHilbertRepresentation ψ)) :=
  (operatorBicommutant_le_of_le _ _
    (trace_elemental_map_le_bicommutant ψ _ _
      (represented_mem_subalgebra_bicommutant (traceHilbertRepresentation ψ) _
        (haarUnitary_mem_semicircleHaarFamilyAlgebra ψ B X hx j))))
    (standardSemicircle_mem_haar_bicommutant ψ (X j) (hx j))

theorem haarFamily_bicommutant_eq_ambient {J : Type*} (ψ : FaithfulTracialState C)
    (B : StarSubalgebra ℂ C) (X : J → C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (hgen : (StarAlgebra.adjoin ℂ ((B : Set C) ∪ Set.range X)).topologicalClosure = ⊤) :
    operatorBicommutant ((semicircleHaarFamilyAlgebra ψ B X hx).map
      (traceHilbertRepresentation ψ)) = operatorBicommutant (traceHilbertRepresentation ψ).range := by
  have hle : (StarAlgebra.adjoin ℂ ((B : Set C) ∪ Set.range X)).topologicalClosure ≤
      (operatorBicommutant ((semicircleHaarFamilyAlgebra ψ B X hx).map
        (traceHilbertRepresentation ψ))).toStarSubalgebra.comap (traceHilbertRepresentation ψ) :=
    StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le (fun _ ha => ha.elim
        (fun hb => represented_mem_subalgebra_bicommutant (traceHilbertRepresentation ψ) _
          (coefficient_le_semicircleHaarFamilyAlgebra ψ B X hx hb))
        (fun ⟨j, hj⟩ => hj ▸ semicircular_mem_haarFamily_bicommutant ψ B X hx j)))
      ((operatorBicommutant_isClosed _).preimage (map_continuous (traceHilbertRepresentation ψ)))
  rw [hgen] at hle
  exact le_antisymm
    (operatorBicommutant_le_of_le _ _ (fun _ ⟨a, _, ha⟩ =>
      ha ▸ (gnsRepresentationIntoBicommutant (traceHilbertRepresentation ψ) a).property))
    (operatorBicommutant_le_of_le _ _ (fun _ ⟨a, ha⟩ =>
      ha ▸ hle (show a ∈ (⊤ : StarSubalgebra ℂ C) from trivial)))

theorem haarFamily_representation_cyclic {J : Type*} (ψ : FaithfulTracialState C)
    (B : StarSubalgebra ℂ C) (X : J → C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (hgen : (StarAlgebra.adjoin ℂ ((B : Set C) ∪ Set.range X)).topologicalClosure = ⊤) :
    DenseRange (cyclicEvaluation
      ((semicircleHaarFamilyAlgebra ψ B X hx).map (traceHilbertRepresentation ψ)).subtype.toAlgHom
      (traceHilbertInclusion (faithfulTraceOfState ψ) 1)) := by
  change ∀ ξ, ξ ∈ closedOperatorOrbit
    ((semicircleHaarFamilyAlgebra ψ B X hx).map (traceHilbertRepresentation ψ))
    (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
  exact fun ξ => (traceHilbertRepresentation_cyclic ψ).induction_on ξ
    (Submodule.isClosed_topologicalClosure _)
    (fun a => bicommutant_vector_mem_closedOrbit _ _ (traceHilbertRepresentation ψ a)
      ((operatorBicommutant_coe
        ((semicircleHaarFamilyAlgebra ψ B X hx).map (traceHilbertRepresentation ψ))) ▸
        (show traceHilbertRepresentation ψ a ∈ operatorBicommutant
          ((semicircleHaarFamilyAlgebra ψ B X hx).map (traceHilbertRepresentation ψ)) from
          (haarFamily_bicommutant_eq_ambient ψ B X hx hgen).symm ▸
            (gnsRepresentationIntoBicommutant (traceHilbertRepresentation ψ) a).property)))

end CStarAbsorption
