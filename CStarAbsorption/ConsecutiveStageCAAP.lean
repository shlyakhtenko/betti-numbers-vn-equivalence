import CStarAbsorption.IntrinsicSuccessor
import CStarAbsorption.IncreasingCAAPLimit

/-! Consecutive implemented CAAP for the actual semicircular stages. -/
namespace CStarAbsorption
open Complementation
open scoped ComplexOrder CStarAlgebra
set_option maxHeartbeats 800000

theorem semicircularCAAP_consecutive_step {B C : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    [TopologicalSpace.SeparableSpace C]
    (L N Q R : StarSubalgebra ℂ C) [IsClosed (L : Set C)] [IsClosed (N : Set C)]
    (hLN : L ≤ N) (hQL : Q ≤ L) (hRL : R ≤ L)
    (i : L.comap N.subtype →⋆ₐ[ℂ] B) (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] B)
    (l : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (φ : FaithfulTracialState B) (ψ : FaithfulTracialState C)
    (hi : ∀ a : L.comap N.subtype, φ.positiveMap (i a) = ψ.positiveMap (a : N))
    (hj : ∀ s, φ.positiveMap (j s) = semicircleIntervalComplexIntegral s)
    (hl : ∀ s, ψ.positiveMap (l s) = semicircleIntervalComplexIntegral s)
    (hf : FreeFactorFamily (fun b : Bool => if b then i.range.toSubalgebra
      else j.range.toSubalgebra) φ.positiveMap.toLinearMap)
    (hg : FreeFactorFamily (fun b : Bool => if b then N.toSubalgebra
      else l.range.toSubalgebra) ψ.positiveMap.toLinearMap)
    (hgenB : (StarAlgebra.adjoin ℂ (Set.range i ∪ {j semicircleComplexCoordinate})).topologicalClosure
      = ⊤)
    (hgenC : (StarAlgebra.adjoin ℂ (Set.range N.subtype ∪ {l semicircleComplexCoordinate})).topologicalClosure
      = ⊤)
    (hN : RelativeNormCAAPWithImplementation (fun a : N => ψ.positiveMap a)
      (L.comap N.subtype) (Q.comap N.subtype) (R.comap N.subtype))
    (hB : RelativeNormCAAPWithImplementation φ.positiveMap i.range
      (((Q.comap N.subtype).comap (L.comap N.subtype).subtype).map i)
      (((R.comap N.subtype).comap (L.comap N.subtype).subtype).map i)) :
    RelativeNormCAAPWithImplementation ψ.positiveMap N Q R := by
  let hclosed : IsClosed ((L.comap N.subtype : StarSubalgebra ℂ N) : Set N) :=
    (show IsClosed (L : Set C) from inferInstance).preimage continuous_subtype_val
  have hs := @semicircularCAAP_successor N _ B C _ _ _ _ _ _ _
    (L.comap N.subtype) (Q.comap N.subtype) (R.comap N.subtype) hclosed (fun _ ha => hQL ha) (fun _ ha => hRL ha) i j N.subtype l φ ψ
    hi hj hl hf
    ((congrArg (fun S : StarSubalgebra ℂ C => FreeFactorFamily
      (fun b : Bool => if b then S.toSubalgebra else l.range.toSubalgebra)
        ψ.positiveMap.toLinearMap) (starSubalgebra_subtype_range N)).mpr hg) hgenB hgenC hN hB
  exact (congrArg₂ (fun Q' R' : StarSubalgebra ℂ C =>
    RelativeNormCAAPWithImplementation ψ.positiveMap N Q' R')
    (subtype_map_comap_of_le N Q (hQL.trans hLN))
    (subtype_map_comap_of_le N R (hRL.trans hLN))).mp
      ((congrArg (fun N' : StarSubalgebra ℂ C => RelativeNormCAAPWithImplementation
        ψ.positiveMap N' ((Q.comap N.subtype).map N.subtype)
          ((R.comap N.subtype).map N.subtype)) (starSubalgebra_subtype_range N)).mp hs)


variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [TopologicalSpace.SeparableSpace C]

theorem semicircularCAAP_consecutive_from_comparison_stage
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
    RelativeNormCAAPWithImplementation ψ.positiveMap N Q R := by
  have hLS : L ≤ S := fun a ha => hgenS ▸
    subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inl ha))
  have hx : l semicircleComplexCoordinate ∈ S := hgenS ▸
    subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl))
  letI := closedStarSubalgebra_starOrderedRing S
  refine semicircularCAAP_consecutive_step L N Q R hLN hQL hRL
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

theorem freeGroup_caap_consecutive_successor {ι : Type} [DecidableEq ι]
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
    RelativeNormCAAPWithImplementation ψ.positiveMap N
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
  refine semicircularCAAP_consecutive_from_comparison_stage k.range N S Q R
    hkN hQL hRL l ψ hl hg hgen rfl hN ?_
  refine freeGroup_generated_stage_relative_caap k l ψ S hk hl ?_ rfl i j hij
  refine freeFactorFamily_pullback (AlgHom.id ℂ C) _ _ ψ.positiveMap.toLinearMap ?_ hg
  intro b a ha
  cases b
  · exact ha
  · exact hkN ha

theorem freeGroup_generated_stage_caap_consecutive {ι : Type} [DecidableEq ι]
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
      (N.comap P.subtype)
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
  have hs : RelativeNormCAAPWithImplementation (closedStageState ψ P).positiveMap (N.comap P.subtype)
      (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        kP (regularElement (FreeGroup.of a.val))))).topologicalClosure
      (StarAlgebra.elemental ℂ (kP (regularElement (FreeGroup.of i)))) := by
    refine @freeGroup_caap_consecutive_successor P _ _ _ _ ι _ kP hclosedK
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
  erw [codRestrict_closed_generator_algebra k P (inferInstance) hkP,
    subtype_elemental_eq_comap P (inferInstance)] at hs
  exact hs

theorem freeGroup_consecutive_stage_caap {ι : Type} [DecidableEq ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C) [IsClosed (k.range : Set C)]
    (l : ℕ → C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ n f, ψ.positiveMap (l n f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun a =>
      (sequenceFactorAlgebra k.range (fun n => l n semicircleComplexCoordinate) a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (i j : ι) (hij : i ≠ j) (n : ℕ) :
    let D := finiteExtensionAlgebra k.range (fun n => l n semicircleComplexCoordinate) (n + 1)
    RelativeNormCAAPWithImplementation (fun a : D => ψ.positiveMap a.val)
      ((finiteExtensionAlgebra k.range (fun n => l n semicircleComplexCoordinate) n).comap D.subtype)
      (((StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure).comap D.subtype)
      ((StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))).comap D.subtype) := by
  let X := fun n => l n semicircleComplexCoordinate
  let φ : C →L[ℂ] ℂ := { ψ.positiveMap.toLinearMap with cont := map_continuous ψ.positiveMap }
  letI := finiteExtensionAlgebra_isClosed k.range X n
  letI := finiteExtensionAlgebra_isClosed k.range X (n + 1)
  refine freeGroup_generated_stage_caap_consecutive k
    (finiteExtensionAlgebra k.range X n) (finiteExtensionAlgebra k.range X (n + 1))
    (finiteExtensionAlgebra_base_le k.range X n) (l n) ψ hk (hl n) ?_
    (finiteExtensionAlgebra_succ k.range X n).symm i j hij (freeGroup_finite_stage_caap k l ψ hk hl hf i j hij n)
  refine freeFactorFamily_pullback (AlgHom.id ℂ C) _ _ ψ.positiveMap.toLinearMap ?_
    (finiteExtensionAlgebra_free_next k.range X φ ψ.normalized hf n)
  intro b a ha
  cases b
  · exact semicircleHom_range_le_elemental (l n) ha
  · exact ha


/-- Countable absorption for a generated, natural-indexed semicircular realization. -/
theorem freeGroup_countable_relative_caap {ι : Type} [DecidableEq ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C) [IsClosed (k.range : Set C)]
    (l : ℕ → C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ n f, ψ.positiveMap (l n f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun a =>
      (sequenceFactorAlgebra k.range (fun n => l n semicircleComplexCoordinate) a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (hgen : countableExtensionAlgebra k.range (fun n => l n semicircleComplexCoordinate) = ⊤)
    (i j : ι) (hij : i ≠ j) :
    RelativeNormCAAPWithImplementation ψ.positiveMap k.range
      (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure
      (StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))) :=
  let X := fun n => l n semicircleComplexCoordinate
  let Q := (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
    k (regularElement (FreeGroup.of a.val))))).topologicalClosure
  let R := StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))
  let hQ : Q ≤ k.range := StarSubalgebra.topologicalClosure_minimal
    (StarAlgebra.adjoin_le (fun (x : C)
      (hx : x ∈ Set.range (fun a : {a : ι // a ≠ i} => k (regularElement (FreeGroup.of a.val)))) =>
        match hx with | ⟨a, ha⟩ => ⟨regularElement (FreeGroup.of a.val), ha⟩)) (inferInstance)
  let hR : R ≤ k.range := StarAlgebra.elemental.le_of_mem (inferInstance) ⟨_, rfl⟩
  letI : ∀ n, IsClosed (finiteExtensionAlgebra k.range X n : Set C) :=
    finiteExtensionAlgebra_isClosed k.range X
  let h := relativeNormCAAPWithImplementation_increasing_zero ψ.positiveMap
    (map_continuous ψ.positiveMap) (finiteExtensionAlgebra k.range X)
    (finiteExtensionAlgebra_mono k.range X)
    (finiteExtensionAlgebra_union_dense k.range X hgen) Q R
    (hQ.trans (finiteExtensionAlgebra_base_le k.range X 0))
    (hR.trans (finiteExtensionAlgebra_base_le k.range X 0))
    (freeGroup_consecutive_stage_caap k l ψ hk hl hf i j hij)
  (congrArg (fun B : StarSubalgebra ℂ C =>
    RelativeNormCAAPWithImplementation ψ.positiveMap B Q R)
    (finiteExtensionAlgebra_zero k.range X (inferInstance))).mp h

end CStarAbsorption
