import CStarAbsorption.SemicircularComplexCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The vacuum norm of a continuous function of the semicircular operator. -/
namespace CStarAbsorption
open MeasureTheory

noncomputable def semicircularGlobalCalculus (G : Type*) [One G] (f : C(ℝ, ℂ)) :
    ListHilbert G →L[ℂ] ListHilbert G :=
  semicircularComplexCalculus G (f.restrict (Set.Icc (-2 : ℝ) 2))

theorem semicircularGlobalCalculus_star_mul (G : Type*) [One G] (f : C(ℝ, ℂ)) :
    star (semicircularGlobalCalculus G f) * semicircularGlobalCalculus G f =
      semicircularGlobalCalculus G (star f * f) := by
  unfold semicircularGlobalCalculus
  have h : (star f * f).restrict (Set.Icc (-2 : ℝ) 2) =
      star (f.restrict (Set.Icc (-2 : ℝ) 2)) * f.restrict (Set.Icc (-2 : ℝ) 2) := by
    ext x
    rfl
  rw [h, map_mul, map_star]

theorem semicircularGlobalCalculus_vacuum_norm_sq (G : Type*) [Group G] (f : C(ℝ, ℂ)) :
    ‖semicircularGlobalCalculus G f (vacuum G)‖ ^ 2 =
      ∫ x, ‖f x‖ ^ 2 ∂semicircleMeasure := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← integral_complex_ofReal]
  calc
    _ = vacuumFunctional (star (semicircularGlobalCalculus G f) *
        semicircularGlobalCalculus G f) := by
      rw [vacuumFunctional_star_mul, inner_self_eq_norm_sq_to_K]
      rfl
    _ = ∫ x, (star f * f) x ∂semicircleMeasure := by
      rw [semicircularGlobalCalculus_star_mul]
      exact semicircularComplexCalculus_vacuum_restrict G (star f * f)
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        change star (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq])

theorem semicircularGlobalCalculus_sub (G : Type*) [One G] (f g : C(ℝ, ℂ)) :
    semicircularGlobalCalculus G (f - g) =
      semicircularGlobalCalculus G f - semicircularGlobalCalculus G g := by
  unfold semicircularGlobalCalculus
  have h : (f - g).restrict (Set.Icc (-2 : ℝ) 2) =
      f.restrict (Set.Icc (-2 : ℝ) 2) - g.restrict (Set.Icc (-2 : ℝ) 2) := by
    ext x
    rfl
  rw [h, map_sub]

noncomputable def semicircleGlobalCoordinate : C(ℝ, ℂ) :=
  ⟨Complex.ofReal, Complex.continuous_ofReal⟩

theorem semicircularGlobalCalculus_coordinate (G : Type*) [One G] :
    semicircularGlobalCalculus G semicircleGlobalCoordinate = semicircularOperator G :=
  semicircularComplexCalculus_coordinate G

theorem semicircularGlobalCalculus_norm_le (G : Type*) [One G] (f : C(ℝ, ℂ))
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ‖f x‖ ≤ C) :
    ‖semicircularGlobalCalculus G f‖ ≤ C := by
  unfold semicircularGlobalCalculus
  rw [(semicircularComplexCalculus_isometry G).norm_map_of_map_zero
    (map_zero (semicircularComplexCalculus G))]
  exact (ContinuousMap.norm_le _ hC).mpr (fun x => hf x x.property)

end CStarAbsorption
