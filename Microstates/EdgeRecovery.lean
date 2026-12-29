import Microstates.EdgeInterval

namespace Microstates.EdgeRecovery
open CStarAbsorption EdgeFold EdgeInterval WickCalculus EdgeShift
open scoped ComplexOrder CStarAlgebra ContinuousFunctionalCalculus
noncomputable section
variable {A : Type} [CStarAlgebra A]

theorem localize (F : D →⋆ₐ[ℂ] A) (p : A) (idem : p*p = p)
    (comm : p*F semicircleComplexCoordinate = F semicircleComplexCoordinate*p)
    (S : StarSubalgebra ℂ A) (hp : p ∈ S) (hx : p*F semicircleComplexCoordinate ∈ S)
    (f : D) : p*F f ∈ closure (S : Set A) := by
  refine (intervalComplexPolynomial_dense PUnit.{1}).induction_on f ?_ ?_
  · exact isClosed_closure.preimage (continuous_const.mul (map_continuous F))
  · intro r
    apply subset_closure
    have pw (n : ℕ) : p*(F semicircleComplexCoordinate)^n ∈ S := by
      induction n with
      | zero => simpa using hp
      | succ n ih =>
        rw [pow_succ']
        have b := S.mul_mem hx ih
        rwa [← mul_assoc,mul_assoc p _ p,← comm,← mul_assoc,idem,mul_assoc] at b
    induction r using Polynomial.induction_on' with
    | add _ _ a b => rw [map_add,map_add,mul_add]; exact S.add_mem a b
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,intervalComplexPolynomial,map_mul,
        map_pow,Polynomial.aeval_C,Polynomial.aeval_X,Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc,one_mul,map_smul,map_pow,mul_smul_comm]
      exact S.smul_mem (pw n) c

def foldMap : C(SemicircleInterval,SemicircleInterval) :=
  ⟨fun t => ⟨fold t.val,circleSemicircle_bounds _⟩,
    (continuous_fold.comp continuous_subtype_val).subtype_mk
      (fun t => circleSemicircle_bounds (SemicirclePhase.phase t.val))⟩

def undo : D := ⟨fun t => (unfoldAbs t.val : ℂ),
  Complex.continuous_ofReal.comp (continuous_unfoldAbs.comp continuous_subtype_val)⟩

theorem recover (F : D →⋆ₐ[ℂ] A) (p : A) (idem : p*p = p)
    (comm : p*F folded = F folded*p) (S : StarSubalgebra ℂ A)
    (hp : p ∈ S) (hx : p*F folded ∈ S) :
    p*F magnitude ∈ closure (S : Set A) := by
  let G := foldMap.compStarAlgHom' ℂ ℂ
  have e : G undo = magnitude := by
    apply ContinuousMap.ext
    intro t
    exact congrArg Complex.ofReal (EdgeFold.recover t.property)
  rw [← e]
  exact localize (F.comp G) p idem comm S hp hx undo

theorem belongs (F : D →⋆ₐ[ℂ] A) (S : StarSubalgebra ℂ A)
    (hx : F semicircleComplexCoordinate ∈ S) (f : D) :
    F f ∈ closure (S : Set A) := by
  simpa only [one_mul] using localize F 1 (one_mul 1) (by rw [one_mul,mul_one])
    S S.one_mem (by rwa [one_mul]) f

end
end Microstates.EdgeRecovery
