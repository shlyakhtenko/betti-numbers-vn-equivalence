import CStarAbsorption.FreeProductDerivation

/-! # Opposite algebras with conjugated complex scalars -/
namespace CStarAbsorption
open MulOpposite

def ConjugateOpposite (A : Type*) := Aᵐᵒᵖ

variable (A : Type*) [Ring A] [Algebra ℂ A]

abbrev conjugateOppositeRing : Ring (ConjugateOpposite A) := inferInstanceAs (Ring Aᵐᵒᵖ)
attribute [instance] conjugateOppositeRing

noncomputable abbrev conjugateOppositeAlgebra : Algebra ℂ (ConjugateOpposite A) :=
  Algebra.compHom Aᵐᵒᵖ (starRingEnd ℂ)
attribute [instance] conjugateOppositeAlgebra

theorem conjugateOpposite_algebraMap (c : ℂ) :
    algebraMap ℂ (ConjugateOpposite A) c = op (algebraMap ℂ A (star c)) := rfl

variable {A} {B : Type*} [Ring B] [Algebra ℂ B] [StarRing A] [StarModule ℂ A]

noncomputable def starToConjugateOpposite (f : A →ₐ[ℂ] B) : A →ₐ[ℂ] ConjugateOpposite B where
  toFun a := op (f (star a))
  map_zero' := by simp; rfl
  map_one' := by simp; rfl
  map_add' a b := by simp; rfl
  map_mul' a b := by simp [star_mul, op_mul]; rfl
  commutes' c := by
    rw [conjugateOpposite_algebraMap, ← f.commutes]
    congr 2
    simp [Algebra.algebraMap_eq_smul_one, star_smul]

theorem starToConjugateOpposite_apply (f : A →ₐ[ℂ] B) (a : A) :
    starToConjugateOpposite f a = op (f (star a)) := rfl

end CStarAbsorption
