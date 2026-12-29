import CStarAbsorption.ClosedStageState

/-! Exact pullbacks of the relative generator algebras to closed stages. -/
namespace CStarAbsorption
variable {C : Type*} [CStarAlgebra C]

theorem subtype_closed_adjoin_eq_comap (N : StarSubalgebra ℂ C)
    (hN : IsClosed (N : Set C)) (s : Set N) :
    (StarAlgebra.adjoin ℂ s).topologicalClosure =
      ((StarAlgebra.adjoin ℂ (N.subtype '' s)).topologicalClosure).comap N.subtype := by
  apply StarSubalgebra.map_injective (f := N.subtype) Subtype.val_injective
  rw [subtype_map_closed_adjoin N hN, subtype_map_comap_of_le N _
    (StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le (fun (x : C) (hx : x ∈ N.subtype '' s) =>
        match hx with | ⟨a, _, ha⟩ => ha ▸ a.property)) hN)]

theorem codRestrict_closed_generator_algebra {A κ : Type*}
    [Ring A] [Algebra ℂ A] [StarRing A]
    (k : A →⋆ₐ[ℂ] C) (N : StarSubalgebra ℂ C) (hN : IsClosed (N : Set C))
    (hkN : ∀ a, k a ∈ N) (u : κ → A) :
    (StarAlgebra.adjoin ℂ (Set.range (fun a => k.codRestrict N hkN (u a)))).topologicalClosure =
      ((StarAlgebra.adjoin ℂ (Set.range (fun a => k (u a)))).topologicalClosure).comap N.subtype := by
  simpa only [← Set.range_comp, Function.comp_def] using
    subtype_closed_adjoin_eq_comap N hN (Set.range (fun a => k.codRestrict N hkN (u a)))

open Complementation
open scoped ComplexOrder

theorem freeGroup_generated_stage_relative_caap {ι : Type} [DecidableEq ι]
    [PartialOrder C] [StarOrderedRing C]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (l : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (N : StarSubalgebra ℂ C) [IsClosed (N : Set C)]
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ f, ψ.positiveMap (l f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun b : Bool => if b then k.range.toSubalgebra
      else l.range.toSubalgebra) ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ (Set.range k ∪ {l semicircleComplexCoordinate})).topologicalClosure = N)
    (i j : ι) (hij : i ≠ j) :
    RelativeNormCAAPWithImplementation (fun a : N => ψ.positiveMap a.val)
      (k.range.comap N.subtype)
      (((StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure).comap N.subtype)
      ((StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))).comap N.subtype) := by
  have hkN : ∀ a, k a ∈ N := fun a => hgen ▸
    subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨a, rfl⟩))
  have hx : l semicircleComplexCoordinate ∈ N := hgen ▸
    subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl))
  have h := freeGroup_stage_relative_caap k l ψ N hkN hx hk hl hf hgen i j hij
  dsimp only at h
  erw [starHom_codRestrict_range,
    codRestrict_closed_generator_algebra k N (inferInstance) hkN,
    subtype_elemental_eq_comap N (inferInstance)] at h
  exact h

/-- The same coefficient algebra included in a second ambient stage. -/
def nestedStageInclusion (L N S : StarSubalgebra ℂ C) (hLN : L ≤ N) (hLS : L ≤ S) :
    L.comap N.subtype →⋆ₐ[ℂ] S :=
  (StarSubalgebra.inclusion hLS).comp
    ((nestedStarSubalgebraEquiv L N hLN).symm : L.comap N.subtype →⋆ₐ[ℂ] L)

theorem nestedStageInclusion_range (L N S : StarSubalgebra ℂ C)
    (hLN : L ≤ N) (hLS : L ≤ S) :
    (nestedStageInclusion L N S hLN hLS).range = L.comap S.subtype :=
  SetLike.ext fun (a : S) => show a ∈ (nestedStageInclusion L N S hLN hLS).range ↔ a.val ∈ L from
    ⟨fun ⟨x, hx⟩ => (congrArg Subtype.val hx) ▸ x.property,
      fun ha => ⟨⟨⟨a.val, hLN ha⟩, ha⟩, Subtype.ext rfl⟩⟩

theorem nestedStageInclusion_relative_image (L N S Q : StarSubalgebra ℂ C)
    (hLN : L ≤ N) (hLS : L ≤ S) (hQL : Q ≤ L) :
    (((Q.comap N.subtype).comap (L.comap N.subtype).subtype).map
      (nestedStageInclusion L N S hLN hLS)) = Q.comap S.subtype :=
  SetLike.ext fun (a : S) =>
    show a ∈ (((Q.comap N.subtype).comap (L.comap N.subtype).subtype).map
      (nestedStageInclusion L N S hLN hLS)) ↔ a.val ∈ Q from
    ⟨fun ⟨_x, hx, he⟩ => (congrArg Subtype.val he) ▸ hx,
      fun ha => ⟨⟨⟨a.val, hLN (hQL ha)⟩, hQL ha⟩, ha, Subtype.ext rfl⟩⟩

end CStarAbsorption
