import CStarAbsorption.FreeProductInduction
import CStarAbsorption.ConjugateOpposite

/-! # The involution on the algebraic free product of complex star algebras -/
namespace CStarAbsorption
open LinearAlgebra MulOpposite

variable {I : Type*} [DecidableEq I] (B : I → Type*)
  [∀ i, Ring (B i)] [∀ i, Algebra ℂ (B i)]
  [∀ i, StarRing (B i)] [∀ i, StarModule ℂ (B i)]

noncomputable def freeProductReverseHom :
    FreeProduct ℂ B →ₐ[ℂ] ConjugateOpposite (FreeProduct ℂ B) :=
  FreeProduct.lift ℂ B (fun {i} => starToConjugateOpposite (FreeProduct.ι ℂ B i))

noncomputable def freeProductStar (x : FreeProduct ℂ B) : FreeProduct ℂ B :=
  unop (freeProductReverseHom B x)

theorem freeProductStar_factor (i : I) (a : B i) :
    freeProductStar B (FreeProduct.ι ℂ B i a) = FreeProduct.ι ℂ B i (star a) := by
  have h := DFunLike.congr_fun (FreeProduct.lift_comp_ι ℂ B
    (fun {i} => starToConjugateOpposite (FreeProduct.ι ℂ B i))) a
  exact congrArg unop h

theorem freeProductStar_add (x y : FreeProduct ℂ B) :
    freeProductStar B (x + y) = freeProductStar B x + freeProductStar B y :=
  congrArg unop ((freeProductReverseHom B).map_add x y)

theorem freeProductStar_mul (x y : FreeProduct ℂ B) :
    freeProductStar B (x * y) = freeProductStar B y * freeProductStar B x :=
  congrArg unop ((freeProductReverseHom B).map_mul x y)

theorem freeProductStar_scalar (c : ℂ) :
    freeProductStar B (algebraMap ℂ (FreeProduct ℂ B) c) =
      algebraMap ℂ (FreeProduct ℂ B) (star c) :=
  congrArg unop ((freeProductReverseHom B).commutes c)

theorem freeProductStar_involutive (x : FreeProduct ℂ B) :
    freeProductStar B (freeProductStar B x) = x := by
  induction x using freeProduct_induction B with
  | hscalar c => rw [freeProductStar_scalar, freeProductStar_scalar, star_star]
  | hfactor i a => rw [freeProductStar_factor, freeProductStar_factor, star_star]
  | hadd x y hx hy => rw [freeProductStar_add, freeProductStar_add, hx, hy]
  | hmul x y hx hy => rw [freeProductStar_mul, freeProductStar_mul, hx, hy]

noncomputable abbrev freeProductStarRing : StarRing (FreeProduct ℂ B) where
  star := freeProductStar B
  star_involutive := freeProductStar_involutive B
  star_mul := freeProductStar_mul B
  star_add := freeProductStar_add B
attribute [instance] freeProductStarRing

noncomputable abbrev freeProductStarModule : StarModule ℂ (FreeProduct ℂ B) where
  star_smul c x := congrArg unop ((freeProductReverseHom B).toLinearMap.map_smul c x)
attribute [instance] freeProductStarModule

noncomputable def freeProductFactorStarHom (i : I) : B i →⋆ₐ[ℂ] FreeProduct ℂ B :=
  { FreeProduct.ι ℂ B i with map_star' := fun a => (freeProductStar_factor B i a).symm }

variable {O : Type*} [Ring O] [Algebra ℂ O] [StarRing O] [StarModule ℂ O]

omit [∀ i, StarModule ℂ (B i)] [StarModule ℂ O] in
theorem freeProductLift_factor (ρ : ∀ i, B i →⋆ₐ[ℂ] O) (i : I) (a : B i) :
    FreeProduct.lift ℂ B (fun {i} => (ρ i).toAlgHom) (FreeProduct.ι ℂ B i a) = ρ i a :=
  DFunLike.congr_fun (FreeProduct.lift_comp_ι ℂ B (fun {i} => (ρ i).toAlgHom)) a

theorem freeProductLift_star (ρ : ∀ i, B i →⋆ₐ[ℂ] O) (x : FreeProduct ℂ B) :
    FreeProduct.lift ℂ B (fun {i} => (ρ i).toAlgHom) (star x) =
      star (FreeProduct.lift ℂ B (fun {i} => (ρ i).toAlgHom) x) := by
  induction x using freeProduct_induction B with
  | hscalar c =>
    change FreeProduct.lift ℂ B (fun {i} => (ρ i).toAlgHom)
      (freeProductStar B (algebraMap ℂ (FreeProduct ℂ B) c)) = _
    rw [freeProductStar_scalar]
    simp [Algebra.algebraMap_eq_smul_one, star_smul]
  | hfactor i a =>
    change FreeProduct.lift ℂ B (fun {i} => (ρ i).toAlgHom)
      (freeProductStar B (FreeProduct.ι ℂ B i a)) = _
    rw [freeProductStar_factor, freeProductLift_factor, freeProductLift_factor, map_star]
  | hadd x y hx hy => simp only [star_add, map_add, hx, hy]
  | hmul x y hx hy => simp only [star_mul, map_mul, hx, hy]

noncomputable def freeProductLiftStarHom (ρ : ∀ i, B i →⋆ₐ[ℂ] O) :
    FreeProduct ℂ B →⋆ₐ[ℂ] O :=
  { FreeProduct.lift ℂ B (fun {i} => (ρ i).toAlgHom) with
    map_star' := freeProductLift_star B ρ }

theorem freeProductDerivation_star (ρ : ∀ i, B i →⋆ₐ[ℂ] O)
    (D : ∀ i, B i →ₗ[ℂ] O)
    (hD : ∀ i a b, D i (a * b) = ρ i a * D i b + D i a * ρ i b)
    (hstar : ∀ i a, D i (star a) = star (D i a)) (x : FreeProduct ℂ B) :
    freeProductDerivation B (fun i => (ρ i).toAlgHom) D hD (star x) =
      star (freeProductDerivation B (fun i => (ρ i).toAlgHom) D hD x) := by
  let E := freeProductDerivation B (fun i => (ρ i).toAlgHom) D hD
  have hzero : E 1 = 0 := representedDerivation_one (freeProductLiftStarHom B ρ) E
    (freeProductDerivation_leibniz B (fun i => (ρ i).toAlgHom) D hD)
  change E (star x) = star (E x)
  induction x using freeProduct_induction B with
  | hscalar c => simp [Algebra.algebraMap_eq_smul_one, star_smul, hzero]
  | hfactor i a =>
    change E (freeProductStar B (FreeProduct.ι ℂ B i a)) = _
    rw [freeProductStar_factor]
    exact (freeProductDerivation_factor B (fun i => (ρ i).toAlgHom) D hD i (star a)).trans
      ((hstar i a).trans (congrArg star
        (freeProductDerivation_factor B (fun i => (ρ i).toAlgHom) D hD i a).symm))
  | hadd x y hx hy => simp only [star_add, map_add, hx, hy]
  | hmul x y hx hy =>
    change E (star (x * y)) = star (E (x * y))
    rw [star_mul]
    simp only [E, freeProductDerivation_leibniz, freeProductLift_star, star_add, star_mul]
    change star (FreeProduct.lift ℂ B (fun {i} => (ρ i).toAlgHom) y) * E (star x) +
      E (star y) * star (FreeProduct.lift ℂ B (fun {i} => (ρ i).toAlgHom) x) = _
    rw [hx, hy]
    exact add_comm _ _

end CStarAbsorption
