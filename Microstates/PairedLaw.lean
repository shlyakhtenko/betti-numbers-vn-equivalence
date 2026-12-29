import Microstates.CornerUniqueness

/-! A star algebra of paired words with identical traces on the two
coordinates is the graph of a trace preserving isomorphism. -/
namespace Microstates.PairedLaw
open CStarAbsorption
open scoped ComplexOrder
noncomputable section
variable {A B : Type} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra B] [PartialOrder B]
    (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)
    (D : StarSubalgebra ℂ (A × B))

def left : D →⋆ₐ[ℂ] A := (StarAlgHom.fst ℂ A B).comp D.subtype
def right : D →⋆ₐ[ℂ] B := (StarAlgHom.snd ℂ A B).comp D.subtype

def Matches : Prop := ∀ x ∈ D, τ.positiveMap x.1 = σ.positiveMap x.2

theorem zero (h : Matches τ σ D) (x : D) : left D x = 0 ↔ right D x = 0 := by
  have e : τ.positiveMap (star (left D x) * left D x) =
      σ.positiveMap (star (right D x) * right D x) :=
    h _ (D.mul_mem (D.star_mem' x.property) x.property)
  constructor
  · intro a; apply σ.faithful; rw [← e,a,mul_zero,map_zero]
  · intro a; apply τ.faithful; rw [e,a,mul_zero,map_zero]

theorem iso (h : Matches τ σ D) :
    ∃ e : (left D).range ≃⋆ₐ[ℂ] (right D).range,
      (∀ x, σ.positiveMap (e x).val = τ.positiveMap x.val) ∧
      ∀ x : D, e ((left D).rangeRestrict x) = (right D).rangeRestrict x := by
  have l : Function.Injective (left D) := by
    intro x y eq
    have q := (zero τ σ D h (x-y)).mp (by rw [map_sub,eq,sub_self])
    rw [map_sub,sub_eq_zero] at q
    exact Subtype.ext (Prod.ext eq q)
  have r : Function.Injective (right D) := by
    intro x y eq
    have q := (zero τ σ D h (x-y)).mpr (by rw [map_sub,eq,sub_self])
    rw [map_sub,sub_eq_zero] at q
    exact Subtype.ext (Prod.ext q eq)
  let a := StarAlgEquiv.ofInjective (left D) l
  let b := StarAlgEquiv.ofInjective (right D) r
  let e := a.symm.trans b
  have f (x : D) : e (a x) = b x := congrArg b (a.symm_apply_apply x)
  refine ⟨e,?_,f⟩
  intro x
  obtain ⟨y,rfl⟩ := a.surjective x
  change σ.positiveMap (e (a y)).val = τ.positiveMap (a y).val
  rw [f]
  exact (h _ y.property).symm

end
end Microstates.PairedLaw
