import CStarAbsorption.JointHaarRegularEquivalence

/-! The represented joint Haar group generates the full original GNS ambient algebra. -/
namespace CStarAbsorption
open Complementation
open scoped ComplexOrder CStarAlgebra
variable {C J : Type*} {G : Type} [Group G] [CStarAlgebra C]
  [PartialOrder C] [StarOrderedRing C]
  (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
  (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))

noncomputable def jointHaarBicommutantPreimage : StarSubalgebra ℂ C :=
  (operatorBicommutant (jointHaarGroupAlgebra k X ψ hx)).toStarSubalgebra.comap
    (traceHilbertRepresentation ψ)

theorem jointHaarBicommutantPreimage_isClosed :
    IsClosed (jointHaarBicommutantPreimage k X ψ hx : Set C) :=
  (operatorBicommutant_isClosed _).preimage (map_continuous (traceHilbertRepresentation ψ))

theorem jointHaar_group_mem_bicommutant (g : Monoid.CoprodI (haarFactorGroup G J)) :
    traceHilbertRepresentation ψ (jointHaarRepresentation k X ψ hx g) ∈
      operatorBicommutant (jointHaarGroupAlgebra k X ψ hx) := by
  change traceHilbertRepresentation ψ (jointHaarRepresentation k X ψ hx g) ∈
    (operatorBicommutant (jointHaarGroupAlgebra k X ψ hx) : Set _)
  rw [operatorBicommutant_coe]
  exact Set.subset_centralizer_centralizer
    (StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self g))

theorem jointHaar_regular_mem_preimage (g : G) :
    k (regularElement g) ∈ jointHaarBicommutantPreimage k X ψ hx :=
  jointHaar_group_mem_bicommutant k X ψ hx
    (Monoid.CoprodI.of (i := none) (M := haarFactorGroup G J) g)

theorem jointHaar_coefficient_mem_preimage (b : reducedGroupAlgebra G) :
    k b ∈ jointHaarBicommutantPreimage k X ψ hx := by
  refine (regularPolynomialInto_dense G).induction_on b
    ((jointHaarBicommutantPreimage_isClosed k X ψ hx).preimage
      (AddMonoidHomClass.continuous_of_bound k 1
        (by simpa only [one_mul] using NonUnitalStarAlgHom.nnnorm_apply_le k))) ?_
  exact fun p => by
    simpa only [regularPolynomialInto_sum, map_sum, map_smul] using
      (jointHaarBicommutantPreimage k X ψ hx).sum_mem (fun g _ =>
        (jointHaarBicommutantPreimage k X ψ hx).smul_mem
          (jointHaar_regular_mem_preimage k X ψ hx g) (p g))

theorem jointHaar_unitary_mem_bicommutant (j : J) :
    traceHilbertRepresentation ψ (standardSemicircleHaarUnitary ψ (X j) (hx j) : C) ∈
      operatorBicommutant (jointHaarGroupAlgebra k X ψ hx) :=
  jointHaar_group_mem_bicommutant k X ψ hx
    (Monoid.CoprodI.of (i := some j) (M := haarFactorGroup G J) (Multiplicative.ofAdd (1 : ℤ)))

theorem jointHaar_semicircular_mem_bicommutant (j : J) :
    traceHilbertRepresentation ψ (X j) ∈
      operatorBicommutant (jointHaarGroupAlgebra k X ψ hx) :=
  (operatorBicommutant_le_of_le _ _
    (trace_elemental_map_le_bicommutant ψ _ _
      (jointHaar_unitary_mem_bicommutant k X ψ hx j)))
    (standardSemicircle_mem_haar_bicommutant ψ (X j) (hx j))

theorem jointHaar_preimage_eq_top
    (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range X)).topologicalClosure = ⊤) :
    jointHaarBicommutantPreimage k X ψ hx = ⊤ := by
  have hle : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range X)).topologicalClosure ≤
      jointHaarBicommutantPreimage k X ψ hx :=
    StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le (fun _ ha => ha.elim
        (fun ⟨b, hb⟩ => hb ▸ jointHaar_coefficient_mem_preimage k X ψ hx b)
        (fun ⟨j, hj⟩ => hj ▸ jointHaar_semicircular_mem_bicommutant k X ψ hx j)))
      (jointHaarBicommutantPreimage_isClosed k X ψ hx)
  rw [hgen] at hle
  exact top_unique hle

theorem jointHaarGroup_bicommutant_eq_ambient
    (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range X)).topologicalClosure = ⊤) :
    operatorBicommutant (jointHaarGroupAlgebra k X ψ hx) =
      operatorBicommutant (traceHilbertRepresentation ψ).range := by
  apply le_antisymm
  · exact operatorBicommutant_le_of_le _ _
      (StarAlgebra.adjoin_le (fun _ ⟨g, hg⟩ => hg ▸
        (gnsRepresentationIntoBicommutant (traceHilbertRepresentation ψ)
          (jointHaarRepresentation k X ψ hx g)).property))
  · exact operatorBicommutant_le_of_le _ _ (fun _ ⟨a, ha⟩ => ha ▸
      (show a ∈ jointHaarBicommutantPreimage k X ψ hx from
        (jointHaar_preimage_eq_top k X ψ hx hgen).symm ▸
          (show a ∈ (⊤ : StarSubalgebra ℂ C) from trivial)))

variable (hk : ∀ b, ψ.positiveMap (k b) = canonicalTrace G b)
  (hf : FreeFactorFamily (fun a =>
    (indexedFamilyFactorAlgebra k.range X a).toSubalgebra) ψ.positiveMap.toLinearMap)
  (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range X)).topologicalClosure = ⊤)

theorem jointHaarRegularEquivalence_image_ambient :
    (jointHaarRegularEquivalence k X ψ hk hx hf hgen).conjStarAlgEquiv ''
        (groupVonNeumannAlgebra (Monoid.CoprodI (haarFactorGroup G J)) : Set _) =
      (faithfulGNSAmbient ψ : Set _) :=
  (jointHaarRegularEquivalence_image_groupVonNeumann k X ψ hk hx hf hgen).trans
    (congrArg (fun S : VonNeumannAlgebra (TraceHilbert (faithfulTraceOfState ψ)) =>
      (S.toStarSubalgebra : Set
        (TraceHilbert (faithfulTraceOfState ψ) →L[ℂ] TraceHilbert (faithfulTraceOfState ψ))))
      (jointHaarGroup_bicommutant_eq_ambient k X ψ hx hgen))

noncomputable def jointHaarAmbientEquiv :
    (groupVonNeumannAlgebra (Monoid.CoprodI (haarFactorGroup G J))).toStarSubalgebra ≃⋆ₐ[ℂ]
      (faithfulGNSAmbient ψ) :=
  operatorSubalgebraEquivOfImage
    (jointHaarRegularEquivalence k X ψ hk hx hf hgen).conjStarAlgEquiv _ _
    (jointHaarRegularEquivalence_image_ambient k X ψ hx hk hf hgen)

theorem jointHaarAmbientEquiv_state
    (a : (groupVonNeumannAlgebra (Monoid.CoprodI (haarFactorGroup G J))).toStarSubalgebra) :
    inner ℂ (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
      ((jointHaarAmbientEquiv k X ψ hx hk hf hgen a :
        TraceHilbert (faithfulTraceOfState ψ) →L[ℂ] TraceHilbert (faithfulTraceOfState ψ))
        (traceHilbertInclusion (faithfulTraceOfState ψ) 1)) =
      inner ℂ (groupDelta 1) ((a : GroupHilbert (Monoid.CoprodI (haarFactorGroup G J)) →L[ℂ]
        GroupHilbert (Monoid.CoprodI (haarFactorGroup G J))) (groupDelta 1)) :=
  jointHaarGroupVonNeumannEquiv_state k X ψ hk hx hf hgen a

theorem jointHaarAmbientEquiv_apply
    (a : (groupVonNeumannAlgebra (Monoid.CoprodI (haarFactorGroup G J))).toStarSubalgebra) :
    (jointHaarAmbientEquiv k X ψ hx hk hf hgen a :
      TraceHilbert (faithfulTraceOfState ψ) →L[ℂ] TraceHilbert (faithfulTraceOfState ψ)) =
      (jointHaarRegularEquivalence k X ψ hk hx hf hgen).conjStarAlgEquiv
        (a : GroupHilbert (Monoid.CoprodI (haarFactorGroup G J)) →L[ℂ]
          GroupHilbert (Monoid.CoprodI (haarFactorGroup G J))) := rfl

end CStarAbsorption
