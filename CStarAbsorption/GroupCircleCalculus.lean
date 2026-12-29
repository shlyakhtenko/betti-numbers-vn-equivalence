import CStarAbsorption.UnitaryCircleCalculus
import CStarAbsorption.PolynomialInclusion

/-! # Circle calculus at concrete regular group unitaries -/
namespace CStarAbsorption

open Complementation MeasureTheory

noncomputable abbrev reducedGroupCStarAlgebra (G : Type*) [Group G] :
    CStarAlgebra (reducedGroupAlgebra G) where

attribute [instance] reducedGroupCStarAlgebra

noncomputable def regularElementMonoidHom (G : Type*) [Group G] : G →* reducedGroupAlgebra G where
  toFun := regularElement
  map_one' := Subtype.ext leftRegularOperator_one
  map_mul' g h := Subtype.ext (leftRegularOperator_mul g h)

theorem regularElement_pow {G : Type*} [Group G] (g : G) (n : ℕ) :
    regularElement (g^n) = (regularElement g)^n := (regularElementMonoidHom G).map_pow g n

noncomputable def regularGroupUnitary {G : Type*} [Group G] (g : G) :
    unitary (reducedGroupAlgebra G) := ⟨regularElement g, by
  apply Unitary.mem_iff.mpr
  rw [regularElement_star]
  constructor
  · change regularElementMonoidHom G g⁻¹ * regularElementMonoidHom G g = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  · change regularElementMonoidHom G g * regularElementMonoidHom G g⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]⟩

noncomputable def groupCircleCalculus {G : Type*} [Group G] (g : G) :
    C(UnitAddCircle, ℂ) →⋆ₐ[ℂ] reducedGroupAlgebra G :=
  unitaryCircleCalculus (regularGroupUnitary g)

theorem groupCircleCalculus_norm_le {G : Type*} [Group G] (g : G)
    (f : C(UnitAddCircle, ℂ)) : ‖groupCircleCalculus g f‖ ≤ ‖f‖ :=
  unitaryCircleCalculus_norm_le _ f

theorem groupCircleCalculus_nat_character {G : Type*} [Group G] (g : G) (n : ℕ) :
    groupCircleCalculus g (fourier (n : ℤ)) = regularElement (g^n) := by
  exact (unitaryCircleCalculus_nat_character (regularGroupUnitary g) n).trans
    (regularElement_pow g n).symm

theorem groupCircleCalculus_neg_nat_character {G : Type*} [Group G] (g : G) (n : ℕ) :
    groupCircleCalculus g (fourier (-(n : ℤ))) = regularElement ((g^n)⁻¹) := by
  have h := unitaryCircleCalculus_neg_nat_character (regularGroupUnitary g) n
  change groupCircleCalculus g (fourier (-(n : ℤ))) = star ((regularElement g)^n) at h
  rw [← regularElement_pow, regularElement_star] at h
  exact h

theorem groupCircleCalculus_character {G : Type*} [Group G] (g : G) (n : ℤ) :
    groupCircleCalculus g (fourier n) = regularElement (g^n) := by
  cases n with
  | ofNat n =>
    change groupCircleCalculus g (fourier (n : ℤ)) = regularElement (g^(n : ℤ))
    rw [zpow_natCast]
    exact groupCircleCalculus_nat_character g n
  | negSucc n =>
    change groupCircleCalculus g (fourier (-((n+1 : ℕ) : ℤ))) =
      regularElement (g^(-((n+1 : ℕ) : ℤ)))
    rw [zpow_neg, zpow_natCast]
    exact groupCircleCalculus_neg_nat_character g (n+1)

theorem groupCircleCalculus_character_trace {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (n : ℤ) :
    canonicalTrace G (groupCircleCalculus g (fourier n)) = ∫ z : UnitAddCircle, fourier n z := by
  rw [groupCircleCalculus_character]
  exact canonicalTrace_infiniteOrder_character g hg n

theorem groupCircleCalculus_polynomial_trace {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (f : C(UnitAddCircle, ℂ))
    (hf : f ∈ (fourierSubalgebra (T := 1))) :
    canonicalTrace G (groupCircleCalculus g f) = ∫ z : UnitAddCircle, f z := by
  have hm : f ∈ (fourierSubalgebra (T := 1)).toSubalgebra.toSubmodule := hf
  rw [fourierSubalgebra_coe] at hm
  clear hf
  induction hm using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n,rfl⟩ := hf
    exact groupCircleCalculus_character_trace g hg n
  | zero => simp
  | add f k hf hk ihf ihk =>
    rw [map_add, map_add, ihf, ihk]
    exact (integral_add (continuous_circle_complex_integrable _ f.continuous)
      (continuous_circle_complex_integrable _ k.continuous)).symm
  | smul a f hf ih =>
    rw [map_smul, map_smul, ih]
    exact (integral_smul a f).symm

end CStarAbsorption
