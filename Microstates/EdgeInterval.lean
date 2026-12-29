import Microstates.EdgeCalculus
import Microstates.EdgeFold

namespace Microstates.EdgeInterval
open CStarAbsorption EdgeFold WickCalculus EdgeShift
open scoped ComplexOrder CStarAlgebra ContinuousFunctionalCalculus
noncomputable section
abbrev D := C(SemicircleInterval, ℂ)
variable {A : Type} [CStarAlgebra A]

theorem intertwine (F G : D →⋆ₐ[ℂ] A) (a : A)
    (eq : a * F semicircleComplexCoordinate = G semicircleComplexCoordinate * a)
    (f : D) : a * F f = G f * a := by
  refine (intervalComplexPolynomial_dense PUnit.{1}).induction_on f ?_ ?_
  · exact isClosed_eq (continuous_const.mul (map_continuous F))
      ((map_continuous G).mul continuous_const)
  · intro r
    have pow (n : ℕ) : a * (F semicircleComplexCoordinate)^n =
        (G semicircleComplexCoordinate)^n * a := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc,eq,mul_assoc]
    induction r using Polynomial.induction_on' with
    | add _ _ h k => rw [map_add,map_add,map_add,mul_add,add_mul,h,k]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,intervalComplexPolynomial,
        map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,map_smul,
        map_pow,map_pow,mul_smul_comm,smul_mul_assoc,pow]

def reflect : C(SemicircleInterval,SemicircleInterval) :=
  ⟨fun t => ⟨-t.val,by constructor <;> linarith [t.property.1,t.property.2]⟩,
    (continuous_subtype_val.neg).subtype_mk (fun t => by constructor <;> linarith [t.property.1,t.property.2])⟩

def flip : D →⋆ₐ[ℂ] D := reflect.compStarAlgHom' ℂ ℂ

theorem mirror (F : D →⋆ₐ[ℂ] A) {p q : A}
    (hp : p * F semicircleComplexCoordinate = F semicircleComplexCoordinate * q)
    (hq : q * F semicircleComplexCoordinate = F semicircleComplexCoordinate * p)
    (f : D) :
    (p+q)*F f = F f*(p+q) ∧ (p-q)*F f = F (flip f)*(p-q) := by
  constructor
  · apply intertwine F F
    rw [add_mul,hp,hq,mul_add,add_comm]
  · have neg : flip semicircleComplexCoordinate = -semicircleComplexCoordinate := by
      ext t
      change ((-t.val : ℝ) : ℂ) = -(t.val : ℂ)
      rw [Complex.ofReal_neg]
    apply intertwine F (F.comp flip)
    rw [StarAlgHom.comp_apply,neg,map_neg,sub_mul,hp,hq,neg_mul,mul_sub,neg_sub]

theorem cuts (F : D →⋆ₐ[ℂ] A) {p q : A}
    (hp : p * F semicircleComplexCoordinate = F semicircleComplexCoordinate * q)
    (hq : q * F semicircleComplexCoordinate = F semicircleComplexCoordinate * p)
    (f : D) : (flip f = f → p*F f = F f*p) ∧ (flip f = -f → p*F f = F f*q) := by
  obtain ⟨a,b⟩ := mirror F hp hq f
  rw [add_mul,mul_add] at a
  rw [sub_mul,mul_sub] at b
  have cancel {x y : A} (e : x+x = y+y) : x = y := by
    have h : (2:ℂ) • x = (2:ℂ) • y := by simpa [two_smul] using e
    exact (smul_right_injective A (by norm_num : (2:ℂ) ≠ 0)) h
  constructor <;> intro h
  · rw [h] at b
    apply cancel
    calc
      _ = (p*F f + q*F f) + (p*F f - q*F f) := by abel
      _ = _ := by rw [a,b]; abel
  · rw [h,map_neg,neg_mul,neg_mul] at b
    apply cancel
    calc
      _ = (p*F f + q*F f) + (p*F f - q*F f) := by abel
      _ = _ := by rw [a,b]; abel

def folded : D := ⟨fun t => (fold t.val : ℂ),
  Complex.continuous_ofReal.comp (continuous_fold.comp continuous_subtype_val)⟩

def magnitude : D := ⟨fun t => Complex.ofReal |t.val|,
  Complex.continuous_ofReal.comp (continuous_subtype_val (p := fun t : ℝ => t ∈ SemicircleInterval)).abs⟩

theorem symmetric : flip folded = folded := by
  apply ContinuousMap.ext
  intro t
  exact congrArg Complex.ofReal (even t.val)

end
end Microstates.EdgeInterval
