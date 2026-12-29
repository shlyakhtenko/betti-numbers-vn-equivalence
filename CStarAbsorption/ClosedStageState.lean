import CStarAbsorption.FreeGroupActualCAAP
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-! Faithful states restricted to the inherited order on closed C*-subalgebras. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

theorem closedStarSubalgebra_sqrt_mem (N : StarSubalgebra ℂ C) [IsClosed (N : Set C)]
    (a : C) (ha : a ∈ N) (hpos : 0 ≤ a) : CFC.sqrt a ∈ N := by
  rw [CFC.sqrt_eq_real_sqrt a hpos]
  exact cfcₙ_mem (𝕜' := ℂ) Real.sqrt (s := N) ha

theorem closedStarSubalgebra_starOrderedRing (N : StarSubalgebra ℂ C)
    [IsClosed (N : Set C)] : StarOrderedRing N := by
  apply StarOrderedRing.of_nonneg_iff'
  · intro x y h z
    change z.val + x.val ≤ z.val + y.val
    simpa only [add_comm] using add_le_add_left (show x.val ≤ y.val from h) z.val
  · intro a
    constructor
    · intro ha
      refine ⟨⟨CFC.sqrt a.val, closedStarSubalgebra_sqrt_mem N a.val a.property ha⟩, ?_⟩
      apply Subtype.ext
      change a.val = star (CFC.sqrt a.val) * CFC.sqrt a.val
      rw [(CFC.sqrt_nonneg a.val).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self a.val ha]
    · rintro ⟨b, rfl⟩
      exact star_mul_self_nonneg b.val

noncomputable def closedStageState (φ : FaithfulTracialState C)
    (N : StarSubalgebra ℂ C) [IsClosed (N : Set C)] :
    letI := closedStarSubalgebra_starOrderedRing N
    FaithfulTracialState N := by
  letI := closedStarSubalgebra_starOrderedRing N
  exact {
    positiveMap := {
      φ.positiveMap.toLinearMap.comp N.subtype.toAlgHom.toLinearMap with
      monotone' := fun _ _ hab => φ.positiveMap.monotone hab }
    normalized := φ.normalized
    faithful := fun a ha => Subtype.ext (φ.faithful a.val ha)
    tracial := fun a b => φ.tracial a.val b.val }

omit [StarOrderedRing C] in
theorem closedStageState_apply (φ : FaithfulTracialState C)
    (N : StarSubalgebra ℂ C) [IsClosed (N : Set C)] (a : N) :
    (closedStageState φ N).positiveMap a = φ.positiveMap a.val := rfl

omit [StarOrderedRing C] in
theorem closedStageState_linearMap (φ : FaithfulTracialState C)
    (N : StarSubalgebra ℂ C) [IsClosed (N : Set C)] :
    (closedStageState φ N).positiveMap.toLinearMap =
      φ.positiveMap.toLinearMap.comp N.subtype.toAlgHom.toLinearMap := rfl

omit [StarOrderedRing C] [PartialOrder C] in
theorem starHom_codRestrict_range {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (k : A →⋆ₐ[ℂ] C) (N : StarSubalgebra ℂ C) (hkN : ∀ a, k a ∈ N) :
    (k.codRestrict N hkN).range = k.range.comap N.subtype :=
  SetLike.ext fun (a : N) => show a ∈ (k.codRestrict N hkN).range ↔ a.val ∈ k.range from
    ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩,
      fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩

open Complementation in
theorem freeGroup_stage_relative_caap {ι : Type} [DecidableEq ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (l : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (N : StarSubalgebra ℂ C) [IsClosed (N : Set C)]
    (hkN : ∀ a, k a ∈ N) (hx : l semicircleComplexCoordinate ∈ N)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ f, ψ.positiveMap (l f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun b : Bool => if b then k.range.toSubalgebra
      else l.range.toSubalgebra) ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ (Set.range k ∪ {l semicircleComplexCoordinate})).topologicalClosure = N)
    (i j : ι) (hij : i ≠ j) :
    let kN := k.codRestrict N hkN
    RelativeNormCAAPWithImplementation (fun a : N => ψ.positiveMap a.val) kN.range
      (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        kN (regularElement (FreeGroup.of a.val))))).topologicalClosure
      (StarAlgebra.elemental ℂ (kN (regularElement (FreeGroup.of i)))) := by
  letI := closedStarSubalgebra_starOrderedRing N
  refine freeGroup_actual_relative_caap (k.codRestrict N hkN)
    (semicircleHomRestrict l N (inferInstance) hx) (closedStageState ψ N)
    hk hl ?_ ?_ i j hij
  · refine freeFactorFamily_pullback N.subtype.toAlgHom _ _ ψ.positiveMap.toLinearMap ?_ hf
    intro b a ha
    cases b <;> exact (match ha with | ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩)
  · have h := intrinsic_closed_generation k.range N (inferInstance)
      (fun a ⟨x, hx⟩ => hx ▸ hkN x) ⟨l semicircleComplexCoordinate, hx⟩ hgen
    exact (congrArg (fun S : StarSubalgebra ℂ N =>
      (StarAlgebra.adjoin ℂ ((S : Set N) ∪
        {semicircleHomRestrict l N (inferInstance) hx semicircleComplexCoordinate})).topologicalClosure = ⊤)
      (starHom_codRestrict_range k N hkN)).mpr h

end CStarAbsorption
