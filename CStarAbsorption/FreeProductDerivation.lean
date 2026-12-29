import CStarAbsorption.SandwichDerivation
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.FreeProduct.Basic

/-! # Extending represented derivations through an algebraic free product -/
namespace CStarAbsorption
open LinearAlgebra

variable {A O : Type*} [Ring A] [Algebra ℂ A] [Ring O] [Algebra ℂ O]

noncomputable def derivationJet (ρ : A →ₐ[ℂ] O) (D : A →ₗ[ℂ] O)
    (hD : ∀ a b, D (a * b) = ρ a * D b + D a * ρ b) :
    A →ₐ[ℂ] TrivSqZeroExt O O where
  toFun a := (ρ a, D a)
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_one' := by
    have h := hD 1 1
    simp only [one_mul, map_one, mul_one] at h
    have hz : D 1 = 0 := add_eq_left.mp h.symm
    ext <;> simp [hz]
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact ρ.map_mul a b
    · simpa only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst, TrivSqZeroExt.snd,
        smul_eq_mul, op_smul_eq_mul] using hD a b
  commutes' c := by
    have h := hD 1 1
    simp only [one_mul, map_one, mul_one] at h
    have hz : D 1 = 0 := add_eq_left.mp h.symm
    apply TrivSqZeroExt.ext
    · exact ρ.commutes c
    · change D (algebraMap ℂ A c) = 0
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hz, smul_zero]

theorem derivationJet_fst (ρ : A →ₐ[ℂ] O) (D : A →ₗ[ℂ] O)
    (hD : ∀ a b, D (a * b) = ρ a * D b + D a * ρ b) (a : A) :
    (derivationJet ρ D hD a).fst = ρ a := rfl

theorem derivationJet_snd (ρ : A →ₐ[ℂ] O) (D : A →ₗ[ℂ] O)
    (hD : ∀ a b, D (a * b) = ρ a * D b + D a * ρ b) (a : A) :
    (derivationJet ρ D hD a).snd = D a := rfl

noncomputable def polynomialJet (z ξ : O) : Polynomial ℂ →ₐ[ℂ] TrivSqZeroExt O O :=
  Polynomial.aeval ((z, -ξ) : TrivSqZeroExt O O)

theorem polynomialJet_fst (z ξ : O) :
    (TrivSqZeroExt.fstHom ℂ O O).comp (polynomialJet z ξ) = Polynomial.aeval z := by
  apply Polynomial.algHom_ext
  simp [polynomialJet]

noncomputable def polynomialJetDerivative (z ξ : O) : Polynomial ℂ →ₗ[ℂ] O :=
  ((TrivSqZeroExt.sndHom O O).restrictScalars ℂ).comp (polynomialJet z ξ).toLinearMap

theorem polynomialJetDerivative_X (z ξ : O) :
    polynomialJetDerivative z ξ Polynomial.X = -ξ := by
  change (polynomialJet z ξ Polynomial.X).snd = -ξ
  simp [polynomialJet]

theorem polynomialJetDerivative_leibniz (z ξ : O) (p q : Polynomial ℂ) :
    polynomialJetDerivative z ξ (p * q) =
      Polynomial.aeval z p * polynomialJetDerivative z ξ q +
      polynomialJetDerivative z ξ p * Polynomial.aeval z q := by
  have hf (p : Polynomial ℂ) : (polynomialJet z ξ p).fst = Polynomial.aeval z p :=
    DFunLike.congr_fun (polynomialJet_fst z ξ) p
  change (polynomialJet z ξ (p * q)).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, hf p, hf q]
  rfl

variable {I : Type*} [DecidableEq I] (B : I → Type*)
  [∀ i, Ring (B i)] [∀ i, Algebra ℂ (B i)]
  (ρ : ∀ i, B i →ₐ[ℂ] O) (D : ∀ i, B i →ₗ[ℂ] O)
  (hD : ∀ i a b, D i (a * b) = ρ i a * D i b + D i a * ρ i b)

noncomputable def freeProductJet : FreeProduct ℂ B →ₐ[ℂ] TrivSqZeroExt O O :=
  FreeProduct.lift ℂ B (fun {i} => derivationJet (ρ i) (D i) (hD i))

theorem freeProductJet_factor (i : I) (a : B i) :
    freeProductJet B ρ D hD (FreeProduct.ι ℂ B i a) = derivationJet (ρ i) (D i) (hD i) a := by
  exact DFunLike.congr_fun (FreeProduct.lift_comp_ι ℂ B
    (fun {i} => derivationJet (ρ i) (D i) (hD i))) a

theorem freeProductJet_fst_hom :
    (TrivSqZeroExt.fstHom ℂ O O).comp (freeProductJet B ρ D hD) =
      FreeProduct.lift ℂ B (fun {i} => ρ i) := by
  apply FreeProduct.lift_unique
  intro i
  apply AlgHom.ext
  intro a
  change (freeProductJet B ρ D hD (FreeProduct.ι ℂ B i a)).fst = ρ i a
  rw [freeProductJet_factor, derivationJet_fst]

noncomputable def freeProductDerivation : FreeProduct ℂ B →ₗ[ℂ] O :=
  ((TrivSqZeroExt.sndHom O O).restrictScalars ℂ).comp (freeProductJet B ρ D hD).toLinearMap

theorem freeProductDerivation_factor (i : I) (a : B i) :
    freeProductDerivation B ρ D hD (FreeProduct.ι ℂ B i a) = D i a := by
  change (freeProductJet B ρ D hD (FreeProduct.ι ℂ B i a)).snd = D i a
  rw [freeProductJet_factor, derivationJet_snd]

theorem freeProductDerivation_leibniz (a b : FreeProduct ℂ B) :
    freeProductDerivation B ρ D hD (a * b) =
      FreeProduct.lift ℂ B (fun {i} => ρ i) a * freeProductDerivation B ρ D hD b +
      freeProductDerivation B ρ D hD a * FreeProduct.lift ℂ B (fun {i} => ρ i) b := by
  have hf (x : FreeProduct ℂ B) : (freeProductJet B ρ D hD x).fst =
      FreeProduct.lift ℂ B (fun {i} => ρ i) x :=
    DFunLike.congr_fun (freeProductJet_fst_hom B ρ D hD) x
  change (freeProductJet B ρ D hD (a * b)).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, hf a, hf b]
  rfl

theorem freeProductDerivation_unique (E : FreeProduct ℂ B →ₗ[ℂ] O)
    (hE : ∀ a b, E (a * b) = FreeProduct.lift ℂ B (fun {i} => ρ i) a * E b +
      E a * FreeProduct.lift ℂ B (fun {i} => ρ i) b)
    (hf : ∀ i a, E (FreeProduct.ι ℂ B i a) = D i a) :
    E = freeProductDerivation B ρ D hD := by
  have hj : derivationJet (FreeProduct.lift ℂ B (fun {i} => ρ i)) E hE =
      freeProductJet B ρ D hD := by
    apply FreeProduct.lift_unique
    intro i
    apply AlgHom.ext
    intro a
    apply TrivSqZeroExt.ext
    · exact DFunLike.congr_fun (FreeProduct.lift_comp_ι ℂ B (fun {i} => ρ i)) a
    · exact hf i a
  apply LinearMap.ext
  intro a
  exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hj a)

end CStarAbsorption
