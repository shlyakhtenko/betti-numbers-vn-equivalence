import CStarAbsorption.FreeProductTrace
import CStarAbsorption.HaarFamilyFreeness

/-! The actual joint representation of coefficient group and semicircular Haar factors. -/
namespace CStarAbsorption
open scoped ComplexOrder CStarAlgebra

variable {C J : Type*} {G : Type} [Group G] [CStarAlgebra C]
  [PartialOrder C] [StarOrderedRing C]

def haarFactorGroup (G : Type) (J : Type*) : Option J → Type
  | none => G
  | some _ => Multiplicative ℤ

instance haarFactorGroup_group (a : Option J) : Group (haarFactorGroup G J a) :=
  match a with
  | none => inferInstanceAs (Group G)
  | some _ => inferInstanceAs (Group (Multiplicative ℤ))

noncomputable def jointHaarFactorRepresentation
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j)) :
    ∀ a, haarFactorGroup G J a →* C
  | none => k.toMonoidHom.comp (regularElementMonoidHom G)
  | some j => (unitary C).subtype.comp (standardSemicircleHaarRepresentation ψ (X j) (hx j))

noncomputable def jointHaarRepresentation
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j)) :
    Monoid.CoprodI (haarFactorGroup G J) →* C :=
  Monoid.CoprodI.lift (jointHaarFactorRepresentation k X ψ hx)

theorem jointHaarFactorRepresentation_mem
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (a : Option J) (g : haarFactorGroup G J a) :
    jointHaarFactorRepresentation k X ψ hx a g ∈
      (indexedFamilyFactorAlgebra k.range X a).toSubalgebra := by
  cases a with
  | none => exact ⟨regularElement g, rfl⟩
  | some j => exact standardSemicircleHaar_mem_elemental ψ (X j) (hx j) g.toAdd

theorem jointHaarFactorRepresentation_trace_zero [DecidableEq G]
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hk : ∀ b, ψ.positiveMap (k b) = canonicalTrace G b)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (a : Option J) (g : haarFactorGroup G J a) (hg : g ≠ 1) :
    ψ.positiveMap (jointHaarFactorRepresentation k X ψ hx a g) = 0 := by
  cases a with
  | none =>
    exact (hk (regularElement g)).trans ((canonicalTrace_regularElement (G := G) g).trans (if_neg hg))
  | some j =>
    exact (standardSemicircleHaar_state ψ (X j) (hx j) g.toAdd).trans (if_neg hg)

theorem jointHaarRepresentation_trace [DecidableEq G]
    [DecidableEq (Monoid.CoprodI (haarFactorGroup G J))]
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hk : ∀ b, ψ.positiveMap (k b) = canonicalTrace G b)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (hf : FreeFactorFamily (fun a =>
      (indexedFamilyFactorAlgebra k.range X a).toSubalgebra) ψ.positiveMap.toLinearMap)
    (g : Monoid.CoprodI (haarFactorGroup G J)) :
    ψ.positiveMap (jointHaarRepresentation k X ψ hx g) = if g = 1 then 1 else 0 :=
  freeProduct_canonical_trace _ ψ.positiveMap.toLinearMap ψ.normalized
    (jointHaarFactorRepresentation k X ψ hx)
    (jointHaarFactorRepresentation_mem k X ψ hx)
    (jointHaarFactorRepresentation_trace_zero k X ψ hk hx) hf g

theorem jointHaarFactorRepresentation_unitary
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (a : Option J) (g : haarFactorGroup G J a) :
    jointHaarFactorRepresentation k X ψ hx a g ∈ unitary C := by
  cases a with
  | none => exact Unitary.map_mem k (regularGroupUnitary g).property
  | some j => exact (standardSemicircleHaarRepresentation ψ (X j) (hx j) g).property

theorem jointHaarRepresentation_unitary
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (g : Monoid.CoprodI (haarFactorGroup G J)) :
    jointHaarRepresentation k X ψ hx g ∈ unitary C := by
  induction g using Monoid.CoprodI.induction_on with
  | one => simpa only [map_one] using (unitary C).one_mem
  | of a g => exact jointHaarFactorRepresentation_unitary k X ψ hx a g
  | mul g h hg hh =>
    simpa only [map_mul] using (unitary C).mul_mem hg hh

noncomputable def jointHaarUnitaryRepresentation
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j)) :
    Monoid.CoprodI (haarFactorGroup G J) →* unitary C where
  toFun g := ⟨jointHaarRepresentation k X ψ hx g, jointHaarRepresentation_unitary k X ψ hx g⟩
  map_one' := Subtype.ext (map_one (jointHaarRepresentation k X ψ hx))
  map_mul' g h := Subtype.ext (map_mul (jointHaarRepresentation k X ψ hx) g h)

end CStarAbsorption
