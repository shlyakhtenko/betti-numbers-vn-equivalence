import CStarAbsorption.SemicircularFactorExtension
import CStarAbsorption.NormIsomorphismApproximation
import CStarAbsorption.CAAPComposition
import CStarAbsorption.GroupBicommutantIdentification

/-! Obtain the coefficient equivalence from CAAP in the semicircular induction step. -/
namespace CStarAbsorption
open scoped ComplexOrder CStarAlgebra

variable {D : Type*} [CStarAlgebra D]

theorem relativeNormCAAPWithImplementation_coefficientEquiv
    [TopologicalSpace.SeparableSpace D] (τ : D → ℂ) (hτ : Continuous τ)
    (A Q R : StarSubalgebra ℂ D) [IsClosed (A : Set D)]
    (h : RelativeNormCAAPWithImplementation τ A Q R) :
    ∃ θ : A ≃⋆ₐ[ℂ] D, ∃ T : unitary D,
      (∀ a : A, τ (θ a) = τ a) ∧
      (∀ a : A, (a : D) ∈ Q → θ a = (a : D)) ∧
      (∀ a : A, (a : D) ∈ R → θ a = (T : D) * (a : D) * star (T : D)) :=
  match relativeNormCAAPWithImplementation_nearbyIsomorphisms τ hτ A Q R h
      ∅ Set.finite_empty (Set.empty_subset _) 1 1 zero_lt_one zero_lt_one with
  | ⟨θ, U, ht, hq, _, hl, hr, _, hi⟩ =>
      ⟨θ, ⟨U, Unitary.mem_iff.mpr ⟨hl, hr⟩⟩, ht, hq, hi⟩

theorem subtype_map_comap_of_le (A Q : StarSubalgebra ℂ D) (hQA : Q ≤ A) :
    (Q.comap A.subtype).map A.subtype = Q :=
  SetLike.ext fun (d : D) => show d ∈ (Q.comap A.subtype).map A.subtype ↔ d ∈ Q from
    ⟨fun hd => match StarSubalgebra.mem_map.mp hd with
      | ⟨_, ha, he⟩ => he ▸ ha,
    fun hd => StarSubalgebra.mem_map.mpr ⟨⟨d, hQA hd⟩, hd, rfl⟩⟩

/-- The next coefficient inclusion has strengthened CAAP, using inductive CAAP to choose Θ. -/
theorem semicircularCAAP_successor {B C : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    [TopologicalSpace.SeparableSpace D]
    (A Q R : StarSubalgebra ℂ D) [IsClosed (A : Set D)] (hQA : Q ≤ A) (hRA : R ≤ A)
    (i : A →⋆ₐ[ℂ] B) (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] B)
    (k : D →⋆ₐ[ℂ] C) (l : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (φ : FaithfulTracialState B) (ψ : FaithfulTracialState C)
    (hi : ∀ a : A, φ.positiveMap (i a) = ψ.positiveMap (k a))
    (hj : ∀ s, φ.positiveMap (j s) = semicircleIntervalComplexIntegral s)
    (hl : ∀ s, ψ.positiveMap (l s) = semicircleIntervalComplexIntegral s)
    (hf : FreeFactorFamily (fun b : Bool => if b then i.range.toSubalgebra
      else j.range.toSubalgebra) φ.positiveMap.toLinearMap)
    (hg : FreeFactorFamily (fun b : Bool => if b then k.range.toSubalgebra
      else l.range.toSubalgebra) ψ.positiveMap.toLinearMap)
    (hgenB : (StarAlgebra.adjoin ℂ (Set.range i ∪ {j semicircleComplexCoordinate})).topologicalClosure
      = ⊤)
    (hgenC : (StarAlgebra.adjoin ℂ (Set.range k ∪ {l semicircleComplexCoordinate})).topologicalClosure
      = ⊤)
    (hD : RelativeNormCAAPWithImplementation (fun d => ψ.positiveMap (k d)) A Q R)
    (hB : RelativeNormCAAPWithImplementation φ.positiveMap i.range
      ((Q.comap A.subtype).map i) ((R.comap A.subtype).map i)) :
    RelativeNormCAAPWithImplementation ψ.positiveMap k.range (Q.map k) (R.map k) :=
  match relativeNormCAAPWithImplementation_coefficientEquiv (fun d => ψ.positiveMap (k d))
      ((map_continuous ψ.positiveMap).comp (map_continuous k)) A Q R hD with
  | ⟨θ, T, ht, hq, hr⟩ =>
    match semicircularFactorExtension_caap i j k l θ φ ψ
        (fun a => (hi a).trans (ht a).symm) hj hl hf hg hgenB hgenC
        A.subtype (Q.comap A.subtype) (R.comap A.subtype) T hq hr hB with
    | ⟨_, _, _, _, hc⟩ =>
      (congrArg₂ (fun Q' R' : StarSubalgebra ℂ D =>
        RelativeNormCAAPWithImplementation ψ.positiveMap k.range (Q'.map k) (R'.map k))
        (subtype_map_comap_of_le A Q hQA) (subtype_map_comap_of_le A R hRA)).mp hc

/-- The full finite induction step, including composition with the preceding inclusion. -/
theorem semicircularCAAP_induction_step {B C : Type*}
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
    RelativeNormCAAPWithImplementation ψ.positiveMap L Q R := by
  let hclosed : IsClosed ((L.comap N.subtype : StarSubalgebra ℂ N) : Set N) :=
    (show IsClosed (L : Set C) from inferInstance).preimage continuous_subtype_val
  have hs := @semicircularCAAP_successor N _ B C _ _ _ _ _ _ _
    (L.comap N.subtype) (Q.comap N.subtype) (R.comap N.subtype) hclosed (fun _ ha => hQL ha) (fun _ ha => hRL ha) i j N.subtype l φ ψ
    hi hj hl hf
    ((congrArg (fun S : StarSubalgebra ℂ C => FreeFactorFamily
      (fun b : Bool => if b then S.toSubalgebra else l.range.toSubalgebra)
        ψ.positiveMap.toLinearMap) (starSubalgebra_subtype_range N)).mpr hg) hgenB hgenC hN hB
  apply relativeNormCAAPWithImplementation_trans ψ.positiveMap (map_continuous ψ.positiveMap)
    L N Q R hLN hQL hRL hN
  exact (congrArg₂ (fun Q' R' : StarSubalgebra ℂ C =>
    RelativeNormCAAPWithImplementation ψ.positiveMap N Q' R')
    (subtype_map_comap_of_le N Q (hQL.trans hLN))
    (subtype_map_comap_of_le N R (hRL.trans hLN))).mp
      ((congrArg (fun N' : StarSubalgebra ℂ C => RelativeNormCAAPWithImplementation
        ψ.positiveMap N' ((Q.comap N.subtype).map N.subtype)
          ((R.comap N.subtype).map N.subtype)) (starSubalgebra_subtype_range N)).mp hs)

end CStarAbsorption
