import CStarAbsorption.StandardSemicircleHaar

/-! Freeness of the Haar family constructed from standard semicircular variables. -/
namespace CStarAbsorption
open scoped ComplexOrder CStarAlgebra
variable {C : Type*} [CStarAlgebra C]

theorem indexedFamilyFactorAlgebra_toSubalgebra_none {J : Type*}
    (B : StarSubalgebra ℂ C) (X : J → C) :
    (indexedFamilyFactorAlgebra B X none).toSubalgebra = B.toSubalgebra := rfl

theorem indexedFamilyFactorAlgebra_toSubalgebra_some {J : Type*}
    (B : StarSubalgebra ℂ C) (X : J → C) (j : J) :
    (indexedFamilyFactorAlgebra B X (some j)).toSubalgebra =
      (StarAlgebra.elemental ℂ (X j)).toSubalgebra := rfl

theorem indexedFamily_factor_inclusion {J : Type*}
    (B : StarSubalgebra ℂ C) (X Y : J → C)
    (h : ∀ j, StarAlgebra.elemental ℂ (Y j) ≤ StarAlgebra.elemental ℂ (X j)) :
    ∀ a, (indexedFamilyFactorAlgebra B Y a).toSubalgebra ≤
      (indexedFamilyFactorAlgebra B X a).toSubalgebra := by
  exact fun a => match a with
    | none => (congrArg₂ (fun S T : Subalgebra ℂ C => S ≤ T)
        (indexedFamilyFactorAlgebra_toSubalgebra_none B Y)
        (indexedFamilyFactorAlgebra_toSubalgebra_none B X)).mpr le_rfl
    | some j => (congrArg₂ (fun S T : Subalgebra ℂ C => S ≤ T)
        (indexedFamilyFactorAlgebra_toSubalgebra_some B Y j)
        (indexedFamilyFactorAlgebra_toSubalgebra_some B X j)).mpr (fun _ ha => h j ha)

theorem indexedFamily_free_of_elemental_le {J : Type*}
    (B : StarSubalgebra ℂ C) (X Y : J → C) (φ : C →ₗ[ℂ] ℂ)
    (h : ∀ j, StarAlgebra.elemental ℂ (Y j) ≤ StarAlgebra.elemental ℂ (X j))
    (hf : FreeFactorFamily (fun a => (indexedFamilyFactorAlgebra B X a).toSubalgebra) φ) :
    FreeFactorFamily (fun a => (indexedFamilyFactorAlgebra B Y a).toSubalgebra) φ :=
  freeFactorFamily_mono_factors (indexedFamily_factor_inclusion B X Y h) hf

theorem standardSemicircleHaar_family_free [PartialOrder C] [StarOrderedRing C] {J : Type*}
    (B : StarSubalgebra ℂ C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (hf : FreeFactorFamily (fun a =>
      (indexedFamilyFactorAlgebra B X a).toSubalgebra) ψ.positiveMap.toLinearMap) :
    FreeFactorFamily (fun a => (indexedFamilyFactorAlgebra B
      (fun j => (standardSemicircleHaarUnitary ψ (X j) (hx j) : C)) a).toSubalgebra)
      ψ.positiveMap.toLinearMap :=
  indexedFamily_free_of_elemental_le B X _ ψ.positiveMap.toLinearMap
    (fun j => standardSemicircleHaarUnitary_elemental_le ψ (X j) (hx j)) hf

end CStarAbsorption
