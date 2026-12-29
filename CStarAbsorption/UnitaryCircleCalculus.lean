import CStarAbsorption.HaarCharacterMoments
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-! # Continuous circle functional calculus of a unitary -/
namespace CStarAbsorption

open scoped ContinuousFunctionalCalculus

variable {B : Type*} [CStarAlgebra B]

noncomputable def unitarySpectrumCircle (u : unitary B) : C(spectrum ℂ (u : B), Circle) :=
  ⟨fun z => ⟨z.val, Unitary.spectrum_subset_circle u z.property⟩, continuous_subtype_val.subtype_mk _⟩

noncomputable def unitarySpectrumAddCircle (u : unitary B) :
    C(spectrum ℂ (u : B), UnitAddCircle) :=
  ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).symm : C(Circle, UnitAddCircle)).comp
    (unitarySpectrumCircle u)

noncomputable def unitaryCircleCalculus (u : unitary B) : C(UnitAddCircle, ℂ) →⋆ₐ[ℂ] B :=
  (StarAlgebra.elemental ℂ (u : B)).subtype.comp
    (((continuousFunctionalCalculus (u : B)) : C(spectrum ℂ (u : B), ℂ) →⋆ₐ[ℂ] StarAlgebra.elemental ℂ (u : B)).comp
      ((unitarySpectrumAddCircle u).compStarAlgHom' ℂ ℂ))

theorem unitarySpectrumAddCircle_coordinate (u : unitary B) :
    (unitarySpectrumAddCircle u).compStarAlgHom' ℂ ℂ (fourier 1) =
      (ContinuousMap.id ℂ).restrict (spectrum ℂ (u : B)) := by
  ext z
  simp only [ContinuousMap.compStarAlgHom'_apply, ContinuousMap.comp_apply, fourier_one]
  change (AddCircle.toCircle ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).symm
    (unitarySpectrumCircle u z)) : ℂ) = z.val
  rw [← AddCircle.homeomorphCircle_apply (by norm_num : (1 : ℝ) ≠ 0),
    Homeomorph.apply_symm_apply]
  rfl

theorem unitaryCircleCalculus_coordinate (u : unitary B) :
    unitaryCircleCalculus u (fourier 1) = u := by
  change ((continuousFunctionalCalculus (u : B))
    ((unitarySpectrumAddCircle u).compStarAlgHom' ℂ ℂ (fourier 1)) : B) = _
  rw [unitarySpectrumAddCircle_coordinate, continuousFunctionalCalculus_map_id]

theorem unitaryCircleCalculus_norm_le (u : unitary B) (f : C(UnitAddCircle, ℂ)) :
    ‖unitaryCircleCalculus u f‖ ≤ ‖f‖ :=
  NonUnitalStarAlgHom.norm_apply_le (unitaryCircleCalculus u) f

theorem circle_fourier_nat_pow (n : ℕ) :
    (fourier (n : ℤ) : C(UnitAddCircle, ℂ)) = (fourier 1)^n := by
  induction n with
  | zero => ext z; simp
  | succ n ih =>
    rw [pow_succ, ← ih]
    ext z
    simp only [Nat.cast_add, Nat.cast_one, fourier_add, ContinuousMap.mul_apply]

theorem circle_fourier_neg_star (n : ℤ) :
    (fourier (-n) : C(UnitAddCircle, ℂ)) = star (fourier n) := by
  ext z
  exact fourier_neg

theorem unitaryCircleCalculus_nat_character (u : unitary B) (n : ℕ) :
    unitaryCircleCalculus u (fourier (n : ℤ)) = (u : B)^n := by
  rw [circle_fourier_nat_pow, map_pow, unitaryCircleCalculus_coordinate]

theorem unitaryCircleCalculus_neg_nat_character (u : unitary B) (n : ℕ) :
    unitaryCircleCalculus u (fourier (-(n : ℤ))) = star ((u : B)^n) := by
  rw [circle_fourier_neg_star, map_star, unitaryCircleCalculus_nat_character]

end CStarAbsorption
