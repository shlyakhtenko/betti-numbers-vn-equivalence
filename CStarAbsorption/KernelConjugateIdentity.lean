import CStarAbsorption.CharacterMarginal

/-! # The scalar conjugate-variable integral identity -/
namespace CStarAbsorption

open MeasureTheory

theorem continuous_torus_complex_integrable
    (f : UnitAddCircle × UnitAddCircle → ℂ) (hf : Continuous f) :
    Integrable f ((volume : Measure UnitAddCircle).prod volume) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem antisymmetric_kernel_weight_swap (q : C(UnitAddCircle × UnitAddCircle, ℂ))
    (hq : ∀ z, q z.swap = -q z) (g : C(UnitAddCircle, ℂ)) :
    (∫ x, ∫ y, g y*q (x,y)) = -(∫ x, ∫ y, g x*q (x,y)) := by
  have hi := continuous_torus_complex_integrable (fun z => g z.2*q z)
    ((g.continuous.comp continuous_snd).mul q.continuous)
  rw [integral_integral_swap hi]
  have he : (fun y => ∫ x, g y*q (x,y)) = (fun y => -(∫ x, g y*q (y,x))) := by
    funext y
    calc
      _ = ∫ x, -(g y*q (y,x)) := by
        apply integral_congr_ae
        filter_upwards [] with x
        have h := hq (y,x)
        change q (x,y) = -q (y,x) at h
        rw [h, mul_neg]
      _ = _ := integral_neg _
  rw [he, integral_neg]

theorem kernel_conjugate_integral_identity (q : C(UnitAddCircle × UnitAddCircle, ℂ))
    (hq : ∀ z, q z.swap = -q z) (g : C(UnitAddCircle, ℂ)) :
    (∫ x, ∫ y, (g x-g y)*q (x,y)) = ∫ x, g x*characterMarginal q x := by
  have hi₁ := continuous_torus_complex_integrable (fun z => g z.1*q z)
    ((g.continuous.comp continuous_fst).mul q.continuous)
  have hi₂ := continuous_torus_complex_integrable (fun z => g z.2*q z)
    ((g.continuous.comp continuous_snd).mul q.continuous)
  have he : (∫ x, ∫ y, (g x-g y)*q (x,y)) =
      (∫ x, ∫ y, g x*q (x,y)) - (∫ x, ∫ y, g y*q (x,y)) := by
    calc
      _ = ∫ x, (∫ y, g x*q (x,y)) - (∫ y, g y*q (x,y)) := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp_rw [sub_mul]
        apply integral_sub
        · exact continuous_circle_complex_integrable _
            (continuous_const.mul (q.continuous.comp
              ((continuous_const (y := x)).prodMk continuous_id)))
        · exact continuous_circle_complex_integrable _
            (g.continuous.mul (q.continuous.comp
              ((continuous_const (y := x)).prodMk continuous_id)))
      _ = _ := integral_sub hi₁.integral_prod_left hi₂.integral_prod_left
  rw [he, antisymmetric_kernel_weight_swap q hq g, sub_neg_eq_add, ← two_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [integral_const_mul]
  change 2*(g x*(∫ y, q (x,y))) = g x*(2*(∫ y, q (x,y)))
  ring

theorem kernel_conjugate_pairing_identity (q : C(UnitAddCircle × UnitAddCircle, ℂ))
    (hq : ∀ z, q z.swap = -q z) (hr : ∀ z, (q z).im = 0)
    (g : C(UnitAddCircle, ℂ)) :
    (∫ x, ∫ y, star ((g x-g y)*q (x,y))) =
      ∫ x, star (g x)*characterMarginal q x := by
  have h := kernel_conjugate_integral_identity q hq (star g)
  calc
    _ = ∫ x, ∫ y, ((star g) x-(star g) y)*q (x,y) := by
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      have hs : star (q (x,y)) = q (x,y) := Complex.conj_eq_iff_im.mpr (hr (x,y))
      simp only [star_mul, star_sub, hs, ContinuousMap.star_apply]
      exact mul_comm _ _
    _ = _ := h

noncomputable def circleKernelDerivation (q : C(UnitAddCircle × UnitAddCircle, ℂ))
    (g : C(UnitAddCircle, ℂ)) : C(UnitAddCircle × UnitAddCircle, ℂ) :=
  (g.comp ⟨Prod.fst, continuous_fst⟩-g.comp ⟨Prod.snd, continuous_snd⟩)*q

theorem kernel_conjugate_L2_identity (q : C(UnitAddCircle × UnitAddCircle, ℂ))
    (hq : ∀ z, q z.swap = -q z) (hr : ∀ z, (q z).im = 0)
    (g : C(UnitAddCircle, ℂ)) :
    inner ℂ (ContinuousMap.toLp 2 ((volume : Measure UnitAddCircle).prod volume) ℂ
      (circleKernelDerivation q g))
      (ContinuousMap.toLp 2 ((volume : Measure UnitAddCircle).prod volume) ℂ 1) =
    inner ℂ (ContinuousMap.toLp 2 volume ℂ g)
      (ContinuousMap.toLp 2 volume ℂ (characterMarginal q)) := by
  rw [ContinuousMap.inner_toLp, ContinuousMap.inner_toLp]
  simp only [ContinuousMap.one_apply, one_mul]
  change (∫ z, star (circleKernelDerivation q g z) ∂
    ((volume : Measure UnitAddCircle).prod volume)) = _
  rw [integral_prod _ (continuous_torus_complex_integrable _
    ((circleKernelDerivation q g).continuous.star))]
  change (∫ x, ∫ y, star ((g x-g y)*q (x,y))) = _
  rw [kernel_conjugate_pairing_identity q hq hr g]
  apply integral_congr_ae
  filter_upwards [] with x
  exact mul_comm _ _

end CStarAbsorption
