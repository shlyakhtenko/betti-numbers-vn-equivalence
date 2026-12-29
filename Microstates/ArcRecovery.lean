import Microstates.ArcSample
import Microstates.SampleGenerator

namespace Microstates.ArcRecovery
open CStarAbsorption CircleCauchy CircleModel WeightedArcs MeasureTheory Filter ArcProjection
  ArcSample MomentClosure ThreeSteps
open scoped ComplexOrder Classical
noncomputable section
variable {I A : Type} [Fintype I] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {F : D →⋆ₐ[ℂ] A}
    {w a : I → ℝ} {p : I → A} {x : A}

def inverse (a b t : ℝ) : UnitAddCircle :=
  (a + b * semicircleAngularCDF (Real.arccos (t/2)) : ℝ)

omit [Fintype I] in
theorem recover (hw : ∀ i, 0 < w i) {i : I} {z : UnitAddCircle}
    (hz : coord z ∈ tile w a i) : inverse (a i) (w i) (draw w a i z) = z := by
  let r := (coord z - a i) / w i
  have hr : r ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hz.1.le) (hw i).le,
      (div_le_one (hw i)).mpr (by linarith [hz.2])⟩
  let θ := semicircleAngularCDFOrderIso.symm ⟨r,hr⟩
  have hq : draw w a i z = 2 * Real.cos θ := by
    change semicircleQuantile (Set.projIcc 0 1 _ r) = _
    rw [Set.projIcc_of_mem _ hr]
    rfl
  rw [hq,inverse,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.arccos_cos θ.property.1 θ.property.2,semicircleAngularCDF_inverse]
  have e : a i + w i * r = coord z := by
    unfold r; rw [mul_div_cancel₀ _ (hw i).ne']; ring
  change ((a i + w i * r : ℝ) : UnitAddCircle) = z
  rw [e]
  exact (AddCircle.equivIoc 1 0).symm_apply_apply z

theorem localize (h : Uniform τ F) (hp : ∀ i, Models τ F (flag w a i) (p i))
    (hx : Models τ F (fun z => (signal w a z : ℂ)) x)
    (hw : ∀ i, 0 < w i) (part : ∀ z, ∃! i, coord z ∈ tile w a i)
    (S : StarSubalgebra ℂ A) (ps : ∀ i, p i ∈ S) (xs : x ∈ S) (i : I) (g : D) :
    p i * F g ∈ close τ S := by
  intro ε he
  let u : C(SemicircleInterval, ℂ) :=
    ⟨fun t => g (inverse (a i) (w i) t.val),by
      apply g.continuous.comp
      unfold inverse
      apply (AddCircle.continuous_mk' (1 : ℝ)).comp
      exact continuous_const.add (continuous_const.mul
        (semicircleAngularCDF_continuous.comp (Real.continuous_arccos.comp (by fun_prop))))⟩
  obtain ⟨_,⟨q,rfl⟩,hq⟩ := Metric.mem_closure_iff.mp
    (intervalComplexPolynomial_dense PUnit.{1} u) (ε/2) (half_pos he)
  let c := (Real.sqrt (w i) : ℂ)⁻¹
  let y := algebraMap ℂ A c * x
  have ys : y ∈ S := S.mul_mem (S.algebraMap_mem c) xs
  refine ⟨p i * Polynomial.aeval y q,S.mul_mem (ps i) ?_,?_⟩
  · clear hq
    induction q using Polynomial.induction_on' with
    | add _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | monomial n d =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul,map_pow,Polynomial.aeval_X,
        Polynomial.aeval_C]
      exact S.mul_mem (S.algebraMap_mem d) (S.pow_mem ys n)
  · apply lt_of_le_of_lt _ (half_lt_self he)
    have hy := (CirclePolynomial.constant τ F c).mul hx
    apply SampleGenerator.estimate (((hp i).mul (CirclePolynomial.eval hy q)).sub
      ((hp i).mul (CircleModel.continuous τ F g))) h (half_pos he).le
    intro z
    by_cases hz : coord z ∈ tile w a i
    · let t : SemicircleInterval := ⟨draw w a i z, semicircleQuantileReal_bounds _⟩
      have e : u t = g z := congrArg g (recover hw hz)
      rw [dist_comm,dist_eq_norm] at hq
      have v := ((intervalComplexPolynomial q - u).norm_coe_le_norm t).trans hq.le
      rw [ContinuousMap.sub_apply,e,intervalComplexPolynomial_apply] at v
      have r : (Real.sqrt (w i) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hw i)).ne'
      simp only [flag,if_pos hz,one_mul,value part hz,Complex.ofReal_mul,c,
        inv_mul_cancel_left₀ r]
      exact v
    · simpa [flag,hz] using (half_pos he).le

theorem generates (h : Uniform τ F) (hp : ∀ i, Models τ F (flag w a i) (p i))
    (hx : Models τ F (fun z => (signal w a z : ℂ)) x)
    (hw : ∀ i, 0 < w i) (part : ∀ z, ∃! i, coord z ∈ tile w a i)
    (S : StarSubalgebra ℂ A) (ps : ∀ i, p i ∈ S) (xs : x ∈ S) (g : D) :
    F g ∈ close τ S := by
  have m : ∑ i, p i * F g ∈ BoundedClosure.algebra τ S :=
    (BoundedClosure.algebra τ S).sum_mem fun i _ => localize h hp hx hw part S ps xs i g
  rw [← Finset.sum_mul,(blocks h hp part).2,one_mul] at m
  exact m

end
end Microstates.ArcRecovery
