import CStarAbsorption.StageRelativeAlgebras

/-! CAAP induction using the actual one-generator comparison subalgebra. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [TopologicalSpace.SeparableSpace C]

theorem semicircularCAAP_step_from_comparison_stage
    (L N S Q R : StarSubalgebra ℂ C)
    [IsClosed (L : Set C)] [IsClosed (N : Set C)] [IsClosed (S : Set C)]
    (hLN : L ≤ N) (hQL : Q ≤ L) (hRL : R ≤ L)
    (l : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hl : ∀ f, ψ.positiveMap (l f) = semicircleIntervalComplexIntegral f)
    (hg : FreeFactorFamily (fun b : Bool => if b then N.toSubalgebra
      else l.range.toSubalgebra) ψ.positiveMap.toLinearMap)
    (hgenC : (StarAlgebra.adjoin ℂ (Set.range N.subtype ∪
      {l semicircleComplexCoordinate})).topologicalClosure = ⊤)
    (hgenS : (StarAlgebra.adjoin ℂ ((L : Set C) ∪
      {l semicircleComplexCoordinate})).topologicalClosure = S)
    (hN : RelativeNormCAAPWithImplementation (fun a : N => ψ.positiveMap a.val)
      (L.comap N.subtype) (Q.comap N.subtype) (R.comap N.subtype))
    (hS : RelativeNormCAAPWithImplementation (fun a : S => ψ.positiveMap a.val)
      (L.comap S.subtype) (Q.comap S.subtype) (R.comap S.subtype)) :
    RelativeNormCAAPWithImplementation ψ.positiveMap L Q R := by
  have hLS : L ≤ S := fun a ha => hgenS ▸
    subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inl ha))
  have hx : l semicircleComplexCoordinate ∈ S := hgenS ▸
    subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl))
  letI := closedStarSubalgebra_starOrderedRing S
  refine semicircularCAAP_induction_step L N Q R hLN hQL hRL
    (nestedStageInclusion L N S hLN hLS) (semicircleHomRestrict l S (inferInstance) hx)
    l (closedStageState ψ S) ψ (fun _ => rfl) hl hl ?_ hg ?_ hgenC hN ?_
  · refine freeFactorFamily_pullback S.subtype.toAlgHom _ _ ψ.positiveMap.toLinearMap ?_ hg
    intro b a ha
    cases b
    · exact match ha with | ⟨f, hf⟩ => ⟨f, congrArg Subtype.val hf⟩
    · exact hLN ((congrArg (fun T : StarSubalgebra ℂ S => a ∈ T)
        (nestedStageInclusion_range L N S hLN hLS)).mp ha)
  · exact (congrArg (fun T : StarSubalgebra ℂ S =>
      (StarAlgebra.adjoin ℂ ((T : Set S) ∪
        {semicircleHomRestrict l S (inferInstance) hx semicircleComplexCoordinate})).topologicalClosure = ⊤)
      (nestedStageInclusion_range L N S hLN hLS)).mpr
        (semicircleHomRestrict_generation l L S (inferInstance) hLS hx hgenS)
  · erw [nestedStageInclusion_range,
      nestedStageInclusion_relative_image L N S Q hLN hLS hQL,
      nestedStageInclusion_relative_image L N S R hLN hLS hRL]
    exact hS

open Complementation

theorem freeGroup_caap_successor {ι : Type} [DecidableEq ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C) [IsClosed (k.range : Set C)]
    (N : StarSubalgebra ℂ C) [IsClosed (N : Set C)] (hkN : k.range ≤ N)
    (l : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ f, ψ.positiveMap (l f) = semicircleIntervalComplexIntegral f)
    (hg : FreeFactorFamily (fun b : Bool => if b then N.toSubalgebra
      else l.range.toSubalgebra) ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ (Set.range N.subtype ∪
      {l semicircleComplexCoordinate})).topologicalClosure = ⊤)
    (i j : ι) (hij : i ≠ j)
    (hN : RelativeNormCAAPWithImplementation (fun a : N => ψ.positiveMap a.val)
      (k.range.comap N.subtype)
      (((StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure).comap N.subtype)
      ((StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))).comap N.subtype)) :
    RelativeNormCAAPWithImplementation ψ.positiveMap k.range
      (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure
      (StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))) := by
  let Q := (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
    k (regularElement (FreeGroup.of a.val))))).topologicalClosure
  let R := StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))
  let S := (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪
    {l semicircleComplexCoordinate})).topologicalClosure
  have hQL : Q ≤ k.range := StarSubalgebra.topologicalClosure_minimal
    (StarAlgebra.adjoin_le (fun (x : C)
      (hx : x ∈ Set.range (fun a : {a : ι // a ≠ i} => k (regularElement (FreeGroup.of a.val)))) =>
        match hx with | ⟨a, ha⟩ => ⟨regularElement (FreeGroup.of a.val), ha⟩)) (inferInstance)
  have hRL : R ≤ k.range := StarAlgebra.elemental.le_of_mem (inferInstance) ⟨_, rfl⟩
  letI : IsClosed (S : Set C) := isClosed_closure
  refine semicircularCAAP_step_from_comparison_stage k.range N S Q R
    hkN hQL hRL l ψ hl hg hgen rfl hN ?_
  refine freeGroup_generated_stage_relative_caap k l ψ S hk hl ?_ rfl i j hij
  refine freeFactorFamily_pullback (AlgHom.id ℂ C) _ _ ψ.positiveMap.toLinearMap ?_ hg
  intro b a ha
  cases b
  · exact ha
  · exact hkN ha

end CStarAbsorption
