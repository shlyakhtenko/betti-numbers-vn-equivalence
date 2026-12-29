import Microstates.SignApprox
import Microstates.CircleProduct

namespace Microstates.SignLimit
open CStarAbsorption MeasureTheory Filter EdgeInterval
open scoped Topology ComplexOrder CStarAlgebra
noncomputable section

def incl : C(SemicircleInterval,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
def res : C(ℝ,ℂ) →⋆ₐ[ℂ] D := incl.compStarAlgHom' ℂ ℂ

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (F : D →⋆ₐ[ℂ] A) (r : A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

structure Data : Prop where
  proj : star r*r = r
  integral : ∀ f : C(ℝ,ℂ), τ.positiveMap (r*F (res f)) =
    τ.positiveMap r * ∫ t, f t ∂semicircleMeasure

theorem vanish (h : Data τ F r) {I : Type} {l : Filter I} [l.IsCountablyGenerated]
    (f : I → C(ℝ,ℂ)) (M : ℝ)
    (b : ∀ i, ∀ t ∈ SemicircleInterval, ‖f i t‖ ≤ M)
    (lim : ∀ t : ℝ, t ≠ 0 → Tendsto (fun i => f i t) l (𝓝 0)) :
    Tendsto (fun i => J (r*F (res (f i)))) l (𝓝 0) := by
  let g (i : I) := f i * star (f i)
  have t : Tendsto (fun i => ∫ z, g i z ∂semicircleMeasure) l (𝓝 0) := by
    have z : (0:ℂ) = ∫ _ : ℝ, (0:ℂ) ∂semicircleMeasure := by simp
    rw [z]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M^2)
      (.of_forall fun i => (g i).continuous.aestronglyMeasurable) _ (integrable_const _) _
    · refine .of_forall fun i => ?_
      filter_upwards [semicircleMeasure_ae_bounds] with x hx
      change ‖f i x * star (f i x)‖ ≤ _
      rw [norm_mul,norm_star,← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (b i x hx) _
    · filter_upwards [semicircleMeasure_ae_ne_zero] with x hx
      simpa using (lim x hx).mul (lim x hx).star
  have eq (i : I) : ‖J (r*F (res (f i)))‖ =
      Real.sqrt (τ.positiveMap r * ∫ z, g i z ∂semicircleMeasure).re := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner]
    change Real.sqrt (τ.positiveMap _).re = _
    rw [← h.integral (g i),star_mul,mul_assoc,← mul_assoc (star r),h.proj,
      τ.tracial (star _),mul_assoc]
    simp only [g,map_mul,map_star]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [eq]
  simpa using (Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := τ.positiveMap r)).mul t)).sqrt

open SignApprox

def seq (n : ℕ) := r*F (res (approx n))

omit [PartialOrder A] [StarOrderedRing A] in
omit [PartialOrder A] [StarOrderedRing A] in
theorem bound (n : ℕ) : ‖seq F r n‖ ≤ ‖r‖ := by
  apply (norm_mul_le _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply (NonUnitalStarAlgHom.norm_apply_le F _).trans
  exact (ContinuousMap.norm_le _ zero_le_one).mpr fun t => SignApprox.norm n t.val

theorem cauchy (h : Data τ F r) : CauchySeq (fun n => J (seq F r n)) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have t := vanish τ F r h (fun i : ℕ × ℕ => approx i.1 - approx i.2) (1+1)
    (fun i z _ => (norm_sub_le _ _).trans (add_le_add
      (SignApprox.norm i.1 z) (SignApprox.norm i.2 z))) (l := atTop) (by
        intro z hz
        rw [← prod_atTop_atTop_eq]
        simpa only [sub_self] using ((tend z hz).comp tendsto_fst).sub ((tend z hz).comp tendsto_snd))
  simpa only [seq,dist_eq_norm,map_sub,mul_sub,norm_zero] using t.norm

def absolute : C(ℝ,ℂ) := ⟨fun t => Complex.ofReal |t|,
  Complex.continuous_ofReal.comp continuous_id.abs⟩
def coord : C(ℝ,ℂ) := ⟨Complex.ofReal,Complex.continuous_ofReal⟩

theorem timesAbs (h : Data τ F r) :
    Tendsto (fun n => J (seq F r n * F magnitude)) atTop (𝓝 (J (r*F semicircleComplexCoordinate))) := by
  have t := vanish τ F r h (fun n => approx n * absolute - coord) (2+2)
    (l := atTop) (by
      intro i z hz
      change ‖approx i z * Complex.ofReal |z| - (z:ℂ)‖ ≤ _
      have b := abs_le.mpr hz
      apply (norm_sub_le _ _).trans
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,abs_abs,Real.norm_eq_abs]
      exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (SignApprox.norm _ _)).trans b) b)
    (by
      intro z hz
      simpa only [SignApprox.recover z hz,sub_self] using
        ((tend z hz).mul_const (Complex.ofReal |z|)).sub_const (z:ℂ))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [map_sub,map_mul,mul_sub,← mul_assoc,norm_zero] using t.norm

theorem squares (h : Data τ F r) :
    Tendsto (fun n => J (seq F r n * F (res (approx n)))) atTop (𝓝 (J r)) := by
  have t := vanish τ F r h (fun n => approx n * approx n - 1) (1+1)
    (l := atTop) (by
      intro i z _
      change ‖approx i z * approx i z - 1‖ ≤ _
      apply (norm_sub_le _ _).trans
      rw [norm_mul,norm_one]
      exact add_le_add (mul_le_one₀ (SignApprox.norm i z) (norm_nonneg _)
        (SignApprox.norm i z)) le_rfl)
    (by
      intro z hz
      simpa only [square z hz,sub_self] using
        ((tend z hz).mul (tend z hz)).sub_const 1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [seq,map_sub,map_mul,map_one,mul_sub,mul_one,← mul_assoc,norm_zero] using t.norm

end
end Microstates.SignLimit
