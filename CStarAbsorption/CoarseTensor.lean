import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Star.TensorProduct
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Analysis.Complex.Basic

/-! # The algebraic coarse tensor and its flip-adjoint

Tensor multiplication uses the opposite algebra in the second factor. The
flip-adjoint below is separate from the ordinary tensor-product star.
-/
namespace CStarAbsorption

open scoped TensorProduct
open MulOpposite

variable (A : Type*) [Ring A] [Algebra ℂ A]

abbrev CoarseTensor := A ⊗[ℂ] Aᵐᵒᵖ

theorem coarseTensor_mul (a b c d : A) :
    (a ⊗ₜ[ℂ] op b : CoarseTensor A) * (c ⊗ₜ[ℂ] op d) =
      (a * c) ⊗ₜ[ℂ] op (d * b) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  rfl

noncomputable def coarseLeft (a : A) (U : CoarseTensor A) : CoarseTensor A :=
  (a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) * U

noncomputable def coarseRight (U : CoarseTensor A) (b : A) : CoarseTensor A :=
  ((1 : A) ⊗ₜ[ℂ] op b) * U

theorem coarseLeft_tmul (a b c : A) :
    coarseLeft A a (b ⊗ₜ[ℂ] op c) = (a * b) ⊗ₜ[ℂ] op c := by
  simp [coarseLeft, Algebra.TensorProduct.tmul_mul_tmul]

theorem coarseRight_tmul (a b c : A) :
    coarseRight A (a ⊗ₜ[ℂ] op b) c = a ⊗ₜ[ℂ] op (b * c) := by
  simp [coarseRight, Algebra.TensorProduct.tmul_mul_tmul]

theorem coarseLeft_one (U : CoarseTensor A) : coarseLeft A 1 U = U := one_mul U

theorem coarseRight_one (U : CoarseTensor A) : coarseRight A U 1 = U := one_mul U

theorem coarseLeft_right_mul (a : A) (U V : CoarseTensor A) :
    coarseLeft A a (U * V) = coarseLeft A a U * V := (mul_assoc _ _ _).symm

theorem coarseRight_right_mul (b : A) (U V : CoarseTensor A) :
    coarseRight A (U * V) b = coarseRight A U b * V := (mul_assoc _ _ _).symm

noncomputable def coarseRightRegular : Aᵐᵒᵖ →ₐ[ℂ] Module.End ℂ A where
  toFun b := LinearMap.mulRight ℂ (unop b)
  map_one' := by ext x; simp
  map_zero' := by ext x; simp
  map_add' := by intro b c; ext x; simp [mul_add]
  map_mul' := by intro b c; ext x; simp [mul_assoc]
  commutes' := by
    intro c
    ext x
    simp [Algebra.algebraMap_eq_smul_one]

noncomputable def coarseSharp : CoarseTensor A →ₐ[ℂ] Module.End ℂ A :=
  Algebra.TensorProduct.lift (Algebra.lmul ℂ A) (coarseRightRegular A) (fun a b => by
    ext x
    change a * (x * unop b) = (a * x) * unop b
    exact (mul_assoc _ _ _).symm)

theorem coarseSharp_tmul (a : A) (b : Aᵐᵒᵖ) (z : A) :
    coarseSharp A (a ⊗ₜ[ℂ] b) z = a * (z * unop b) := rfl

theorem coarseSharp_mul (U V : CoarseTensor A) (z : A) :
    coarseSharp A (U * V) z = coarseSharp A U (coarseSharp A V z) := by
  rw [map_mul]
  rfl

variable [StarRing A] [StarModule ℂ A]

noncomputable def coarseDagger : CoarseTensor A ≃ₗ⋆[ℂ] CoarseTensor A :=
  (starLinearEquiv ℂ).trans
    ((TensorProduct.comm ℂ A Aᵐᵒᵖ).trans
      (TensorProduct.congr (opLinearEquiv ℂ).symm (opLinearEquiv ℂ)))

theorem coarseDagger_tmul (a : A) (b : Aᵐᵒᵖ) :
    coarseDagger A (a ⊗ₜ[ℂ] b) = star (unop b) ⊗ₜ[ℂ] op (star a) := by
  simp [coarseDagger, LinearEquiv.trans_apply]

theorem coarseDagger_involutive (U : CoarseTensor A) :
    coarseDagger A (coarseDagger A U) = U := by
  induction U using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => simp [coarseDagger_tmul]
  | add U V hU hV => simp only [map_add, hU, hV]

theorem coarseDagger_mul (U V : CoarseTensor A) :
    coarseDagger A (U * V) = coarseDagger A U * coarseDagger A V := by
  induction U using TensorProduct.induction_on with
  | zero => simp only [zero_mul, map_zero]
  | tmul a b =>
    induction V using TensorProduct.induction_on with
    | zero => simp only [mul_zero, map_zero]
    | tmul c d =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, coarseDagger_tmul, star_mul]
    | add V W hV hW => simp only [mul_add, map_add, hV, hW]
  | add U W hU hW => simp only [add_mul, map_add, hU, hW]

theorem coarseDagger_one : coarseDagger A 1 = 1 := by
  change coarseDagger A ((1 : A) ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) = (1 : A) ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)
  simp [coarseDagger_tmul]

theorem coarseDagger_left (a : A) (U : CoarseTensor A) :
    coarseDagger A (coarseLeft A a U) = coarseRight A (coarseDagger A U) (star a) := by
  simp [coarseLeft, coarseRight, coarseDagger_mul, coarseDagger_tmul]

theorem coarseDagger_right (a : A) (U : CoarseTensor A) :
    coarseDagger A (coarseRight A U a) = coarseLeft A (star a) (coarseDagger A U) := by
  simp [coarseLeft, coarseRight, coarseDagger_mul, coarseDagger_tmul]

theorem coarseSharp_dagger (U : CoarseTensor A) (z : A) :
    coarseSharp A (coarseDagger A U) (star z) = star (coarseSharp A U z) := by
  induction U using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, star_zero]
  | tmul a b => simp [coarseDagger_tmul, coarseSharp_tmul, star_mul, mul_assoc]
  | add U V hU hV =>
    simp only [map_add, LinearMap.add_apply, star_add, hU, hV]

end CStarAbsorption
