import CStarAbsorption.GroupInclusion

/-! Tailwise amplification of bounded operators on the group Hilbert space. -/
namespace CStarAbsorption

open Complementation

theorem headAmplification_slice_bound {G : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ : ListHilbert G) (t : List G) :
    ‖T (tailSlice ξ t)‖ ^ (2 : ℕ) ≤ ‖T‖ ^ 2 * ‖tailSlice ξ t‖ ^ 2 := by
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

theorem headAmplification_slice_summable {G : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ : ListHilbert G) :
    Summable (fun t => ‖T (tailSlice ξ t)‖ ^ (2 : ℕ)) := by
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (headAmplification_slice_bound T ξ) ((tailSlice_norm_sq_summable ξ).mul_left _)

theorem headAmplification_coordinate_summable {G : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ : ListHilbert G) :
    Summable (fun w : G × List G => ‖T (tailSlice ξ w.2) w.1‖ ^ (2 : ℕ)) := by
  exact ((summable_prod_of_nonneg
    (f := fun w : List G × G => ‖T (tailSlice ξ w.1) w.2‖ ^ (2 : ℕ))
    (fun _ => sq_nonneg _)).2
    ⟨fun t => hilbert_sq_summable (T (tailSlice ξ t)), by
      simpa only [← hilbert_norm_sq] using headAmplification_slice_summable T ξ⟩).prod_symm

noncomputable def headAmplificationVector {G : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ : ListHilbert G) : ListHilbert G :=
  ⟨fun w => T (tailSlice ξ w.2) w.1, memℓp_gen (by
    simpa using headAmplification_coordinate_summable T ξ)⟩

theorem tailSlice_headAmplificationVector {G : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ : ListHilbert G) (t : List G) :
    tailSlice (headAmplificationVector T ξ) t = T (tailSlice ξ t) := by
  rfl

theorem headAmplificationVector_norm_le {G : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ : ListHilbert G) :
    ‖headAmplificationVector T ξ‖ ≤ ‖T‖ * ‖ξ‖ := by
  have hs : ‖headAmplificationVector T ξ‖ ^ 2 ≤ (‖T‖ * ‖ξ‖) ^ 2 := by
    calc
      ‖headAmplificationVector T ξ‖ ^ 2 = ∑' t, ‖T (tailSlice ξ t)‖ ^ 2 := by
        simp only [norm_sq_eq_tail_sum, tailSlice_headAmplificationVector]
      _ ≤ ∑' t, ‖T‖ ^ 2 * ‖tailSlice ξ t‖ ^ 2 :=
        Summable.tsum_le_tsum (headAmplification_slice_bound T ξ)
          (headAmplification_slice_summable T ξ) ((tailSlice_norm_sq_summable ξ).mul_left _)
      _ = ‖T‖ ^ 2 * ‖ξ‖ ^ 2 := by rw [tsum_mul_left, ← norm_sq_eq_tail_sum]
      _ = (‖T‖ * ‖ξ‖) ^ 2 := (mul_pow _ _ _).symm
  nlinarith [norm_nonneg (headAmplificationVector T ξ),
    mul_nonneg (norm_nonneg T) (norm_nonneg ξ)]

theorem tailSlice_add {G : Type*} (ξ η : ListHilbert G) (t : List G) :
    tailSlice (ξ + η) t = tailSlice ξ t + tailSlice η t := rfl

theorem tailSlice_smul {G : Type*} (c : ℂ) (ξ : ListHilbert G) (t : List G) :
    tailSlice (c • ξ) t = c • tailSlice ξ t := rfl

noncomputable def headAmplificationLinearMap {G : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) : ListHilbert G →ₗ[ℂ] ListHilbert G where
  toFun := headAmplificationVector T
  map_add' ξ η := lp.ext (by
    funext w
    simp only [headAmplificationVector, tailSlice_add, map_add, lp.coeFn_add, Pi.add_apply])
  map_smul' c ξ := lp.ext (by
    funext w
    simp only [headAmplificationVector, tailSlice_smul, map_smul, lp.coeFn_smul, Pi.smul_apply,
      RingHom.id_apply])

noncomputable def headAmplification {G : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) : ListHilbert G →L[ℂ] ListHilbert G :=
  (headAmplificationLinearMap T).mkContinuous ‖T‖ (headAmplificationVector_norm_le T)

theorem headAmplification_apply {G : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ : ListHilbert G) (w : G × List G) :
    headAmplification T ξ w = T (tailSlice ξ w.2) w.1 := rfl

theorem headAmplification_norm_le {G : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) : ‖headAmplification T‖ ≤ ‖T‖ := by
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (headAmplificationVector_norm_le T)

end CStarAbsorption
