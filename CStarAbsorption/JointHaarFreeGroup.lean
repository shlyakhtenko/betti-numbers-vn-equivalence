import CStarAbsorption.JointHaarAmbient
import CStarAbsorption.GroupHilbertCongr
import Mathlib.Logic.Denumerable

/-! The actual joint Haar group is free on the union of the original and added indices. -/
namespace CStarAbsorption

variable (ι J : Type)

def haarFactorIndex : Option J → Type
  | none => ι
  | some _ => Unit

def haarFactorBasis (a : Option J) :
    FreeGroupBasis (haarFactorIndex ι J a) (haarFactorGroup (FreeGroup ι) J a) :=
  match a with
  | none => FreeGroupBasis.ofFreeGroup ι
  | some _ => FreeGroupBasis.ofRepr (FreeGroup.mulEquivIntOfUnique (α := Unit)).symm

def haarFactorIndexEquiv : (Σ a, haarFactorIndex ι J a) ≃ (ι ⊕ J) where
  toFun
    | ⟨none, i⟩ => Sum.inl i
    | ⟨some j, _⟩ => Sum.inr j
  invFun
    | Sum.inl i => ⟨none, i⟩
    | Sum.inr j => ⟨some j, ()⟩
  left_inv := by
    rintro ⟨a, x⟩
    cases a <;> rfl
  right_inv := by
    intro x
    cases x <;> rfl

/-- No cardinality restriction is needed for the group identification. -/
def jointHaarFreeGroupEquiv :
    Monoid.CoprodI (haarFactorGroup (FreeGroup ι) J) ≃* FreeGroup (ι ⊕ J) :=
  ((Monoid.CoprodI.FreeGroupBasis.coprodI (haarFactorBasis ι J)).reindex
    (haarFactorIndexEquiv ι J)).repr

/-- An infinite countable added family gives exactly countably infinite free rank. -/
noncomputable def jointHaarFreeGroupNatEquiv [Countable ι] [Countable J] [Infinite J] :
    Monoid.CoprodI (haarFactorGroup (FreeGroup ι) J) ≃* FreeGroup ℕ :=
  (jointHaarFreeGroupEquiv ι J).trans
    (FreeGroup.freeGroupCongr (Classical.choice (inferInstance : Nonempty ((ι ⊕ J) ≃ ℕ))))

open Complementation
open scoped ComplexOrder CStarAlgebra

variable {ι J} {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C) (X : J → C)
  (ψ : FaithfulTracialState C)
  (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
  (hk : ∀ b, ψ.positiveMap (k b) = canonicalTrace (FreeGroup ι) b)
  (hf : FreeFactorFamily (fun a =>
    (indexedFamilyFactorAlgebra k.range X a).toSubalgebra) ψ.positiveMap.toLinearMap)
  (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range X)).topologicalClosure = ⊤)

/-- The generated GNS algebra is the free-group algebra on all original and added indices. -/
noncomputable def jointHaarFreeGroupAmbientEquiv :
    (groupVonNeumannAlgebra (FreeGroup (ι ⊕ J))).toStarSubalgebra ≃⋆ₐ[ℂ]
      faithfulGNSAmbient ψ :=
  (groupVonNeumannCongr (jointHaarFreeGroupEquiv ι J).symm).trans
    (jointHaarAmbientEquiv k X ψ hx hk hf hgen)

/-- The infinite-family target in Corollary 4.2 is the usual countably generated free group. -/
noncomputable def jointHaarFreeGroupNatAmbientEquiv [Countable ι] [Countable J] [Infinite J] :
    (groupVonNeumannAlgebra (FreeGroup ℕ)).toStarSubalgebra ≃⋆ₐ[ℂ]
      faithfulGNSAmbient ψ :=
  (groupVonNeumannCongr (jointHaarFreeGroupNatEquiv ι J).symm).trans
    (jointHaarAmbientEquiv k X ψ hx hk hf hgen)

end CStarAbsorption
