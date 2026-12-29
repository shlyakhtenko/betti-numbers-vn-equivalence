import Microstates.WickLimit
import Microstates.CircleApprox
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Microstates.CircleCauchy
open MeasureTheory Filter CStarAbsorption
open scoped Topology ComplexOrder CStarAlgebra
noncomputable section
abbrev D := C(UnitAddCircle, ℂ)

theorem dominated {I : Type} {l : Filter I} [l.IsCountablyGenerated]
    {f : UnitAddCircle → ℂ} {g : I → D} {M : ℝ} (bound : ∀ i, ‖g i‖ ≤ M)
    (lim : ∀ᵐ z ∂volume, Tendsto (fun i => g i z) l (𝓝 (f z))) :
    Tendsto (fun i => ∫ z, g i z) l (𝓝 (∫ z, f z)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (.of_forall fun i => (g i).continuous.aestronglyMeasurable) _ (integrable_const M) lim
  exact .of_forall fun i => Filter.Eventually.of_forall fun z =>
    ((g i).norm_coe_le_norm z).trans (bound i)

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (F : D →⋆ₐ[ℂ] A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

def Uniform : Prop := ∀ g : D, τ.positiveMap (F g) = ∫ z, g z

theorem cauchy (h : Uniform τ F) {f : UnitAddCircle → ℂ} {g : ℕ → D} {M : ℝ}
    (bound : ∀ i, ‖g i‖ ≤ M)
    (lim : ∀ᵐ z ∂volume, Tendsto (fun i => g i z) atTop (𝓝 (f z))) :
    CauchySeq (fun n => J (F (g n))) := by
  let d (i : ℕ × ℕ) := g i.1 - g i.2
  have bd (i : ℕ × ℕ) : ‖star (d i) * d i‖ ≤ (M+M)^2 := by
    apply (norm_mul_le _ _).trans
    rw [norm_star (d i), ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (bound _) (bound _))) _
  have t : Tendsto (fun i => ∫ z, (star (d i) * d i) z) atTop (𝓝 (0 : ℂ)) := by
    have e : (0 : ℂ) = ∫ _ : UnitAddCircle, (0 : ℂ) := by simp
    rw [e]
    apply dominated bd
    filter_upwards [lim] with z hz
    have a : Tendsto (fun i : ℕ × ℕ => d i z) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa only [sub_self] using (hz.comp tendsto_fst).sub (hz.comp tendsto_snd)
    simpa using a.star.mul a
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have e (i : ℕ × ℕ) : dist (J (F (g i.1))) (J (F (g i.2))) =
      Real.sqrt (∫ z, (star (d i) * d i) z).re := by
    rw [dist_eq_norm, ← map_sub, ← map_sub, norm_eq_sqrt_re_inner (𝕜 := ℂ),
      traceHilbertInclusion_inner, ← h, map_mul F, map_star F]
    rfl
  simp_rw [e]
  simpa using (Complex.continuous_re.continuousAt.tendsto.comp t).sqrt

end
end Microstates.CircleCauchy
