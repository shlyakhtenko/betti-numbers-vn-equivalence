import CStarAbsorption.NestedStageCAAP

/-! The CAAP successor inside an actual generated closed stage. -/
namespace CStarAbsorption
open Complementation
open scoped ComplexOrder
set_option maxHeartbeats 800000
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [TopologicalSpace.SeparableSpace C]

theorem freeGroup_generated_stage_caap_successor {ι : Type} [DecidableEq ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C) [IsClosed (k.range : Set C)]
    (N P : StarSubalgebra ℂ C) [IsClosed (N : Set C)] [IsClosed (P : Set C)]
    (hkN : k.range ≤ N)
    (l : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ f, ψ.positiveMap (l f) = semicircleIntervalComplexIntegral f)
    (hg : FreeFactorFamily (fun b : Bool => if b then N.toSubalgebra
      else l.range.toSubalgebra) ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ ((N : Set C) ∪ {l semicircleComplexCoordinate})).topologicalClosure = P)
    (i j : ι) (hij : i ≠ j)
    (hN : RelativeNormCAAPWithImplementation (fun a : N => ψ.positiveMap a.val)
      (k.range.comap N.subtype)
      (((StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure).comap N.subtype)
      ((StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))).comap N.subtype)) :
    RelativeNormCAAPWithImplementation (fun a : P => ψ.positiveMap a.val)
      (k.range.comap P.subtype)
      (((StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure).comap P.subtype)
      ((StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))).comap P.subtype) := by
  have hNP : N ≤ P := fun a ha => hgen ▸
    subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inl ha))
  have hx : l semicircleComplexCoordinate ∈ P := hgen ▸
    subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl))
  have hkP : ∀ a, k a ∈ P := fun a => hNP (hkN ⟨a, rfl⟩)
  let kP := k.codRestrict P hkP
  let lP := semicircleHomRestrict l P (inferInstance) hx
  letI := closedStarSubalgebra_starOrderedRing P
  letI hclosedN : IsClosed (N.comap P.subtype : Set P) :=
    (show IsClosed (N : Set C) from inferInstance).preimage continuous_subtype_val
  have hr : kP.range = k.range.comap P.subtype := starHom_codRestrict_range k P hkP
  letI hclosedK : IsClosed (kP.range : Set P) := by
    rw [hr]
    exact (show IsClosed (k.range : Set C) from inferInstance).preimage continuous_subtype_val
  have hs : RelativeNormCAAPWithImplementation (closedStageState ψ P).positiveMap kP.range
      (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        kP (regularElement (FreeGroup.of a.val))))).topologicalClosure
      (StarAlgebra.elemental ℂ (kP (regularElement (FreeGroup.of i)))) := by
    refine @freeGroup_caap_successor P _ _ _ _ ι _ kP hclosedK
      (N.comap P.subtype) hclosedN ?_ lP (closedStageState ψ P)
      hk hl ?_ ?_ i j hij ?_
    · intro a ha
      exact hkN ((congrArg (fun T : StarSubalgebra ℂ P => a ∈ T) hr).mp ha)
    · refine freeFactorFamily_pullback P.subtype.toAlgHom _ _ ψ.positiveMap.toLinearMap ?_ hg
      intro b a ha
      cases b
      · exact match ha with | ⟨f, hf⟩ => ⟨f, congrArg Subtype.val hf⟩
      · exact ha
    · change (StarAlgebra.adjoin ℂ
        (((N.comap P.subtype).subtype.range : Set P) ∪ {lP semicircleComplexCoordinate})).topologicalClosure = ⊤
      rw [starSubalgebra_subtype_range]
      exact semicircleHomRestrict_generation l N P (inferInstance) hNP hx hgen
    · dsimp only [kP]
      erw [starHom_codRestrict_range,
        codRestrict_closed_generator_algebra k P (inferInstance) hkP,
        subtype_elemental_eq_comap P (inferInstance)]
      exact relativeNormCAAPWithImplementation_nested_stage ψ.positiveMap N P k.range _ _ hNP hN
  dsimp only [kP] at hs
  erw [starHom_codRestrict_range, codRestrict_closed_generator_algebra k P (inferInstance) hkP,
    subtype_elemental_eq_comap P (inferInstance)] at hs
  exact hs

theorem freeGroup_finite_stage_caap {ι : Type} [DecidableEq ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C) [IsClosed (k.range : Set C)]
    (l : ℕ → C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ n f, ψ.positiveMap (l n f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun a =>
      (sequenceFactorAlgebra k.range (fun n => l n semicircleComplexCoordinate) a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (i j : ι) (hij : i ≠ j) (n : ℕ) :
    let D := finiteExtensionAlgebra k.range (fun n => l n semicircleComplexCoordinate) n
    RelativeNormCAAPWithImplementation (fun a : D => ψ.positiveMap a.val)
      (k.range.comap D.subtype)
      (((StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure).comap D.subtype)
      ((StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))).comap D.subtype) := by
  induction n with
  | zero => exact finiteExtensionAlgebra_caap_zero ψ.positiveMap k.range _ _ _ (inferInstance)
  | succ n ih =>
    let X := fun n => l n semicircleComplexCoordinate
    let φ : C →L[ℂ] ℂ := { ψ.positiveMap.toLinearMap with cont := map_continuous ψ.positiveMap }
    letI := finiteExtensionAlgebra_isClosed k.range X n
    letI := finiteExtensionAlgebra_isClosed k.range X (n + 1)
    refine freeGroup_generated_stage_caap_successor k
      (finiteExtensionAlgebra k.range X n) (finiteExtensionAlgebra k.range X (n + 1))
      (finiteExtensionAlgebra_base_le k.range X n) (l n) ψ hk (hl n) ?_
      (finiteExtensionAlgebra_succ k.range X n).symm i j hij ih
    refine freeFactorFamily_pullback (AlgHom.id ℂ C) _ _ ψ.positiveMap.toLinearMap ?_
      (finiteExtensionAlgebra_free_next k.range X φ ψ.normalized hf n)
    intro b a ha
    cases b
    · exact semicircleHom_range_le_elemental (l n) ha
    · exact ha

end CStarAbsorption
