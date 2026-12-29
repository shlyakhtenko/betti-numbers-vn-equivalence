import Microstates.CirclePolynomial

namespace Microstates.SampleGenerator
open CStarAbsorption SemicirclePhase CircleModel CircleCauchy MeasureTheory ThreeSteps
  MomentClosure WickChain
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {F : D →⋆ₐ[ℂ] A} {x : A}

theorem estimate {f : UnitAddCircle → ℂ} (a : Models τ F f x) (h : Uniform τ F)
    {r : ℝ} (hr : 0 ≤ r) (b : ∀ z, ‖f z‖ ≤ r) :
    ‖traceHilbertInclusion (faithfulTraceOfState τ) x‖ ≤ r := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), traceHilbertInclusion_inner]
  change Real.sqrt (τ.positiveMap (star x*x)).re ≤ _
  rw [(a.adjoint.mul a).trace h, Real.sqrt_le_iff]
  refine ⟨hr, (Complex.re_le_norm _).trans ?_⟩
  have e : ∀ᵐ z ∂(volume : Measure UnitAddCircle), ‖star (f z)*f z‖ ≤ r^2 := by
    apply Filter.Eventually.of_forall
    intro z
    rw [norm_mul, norm_star, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (b z) _
  simpa using norm_integral_le_of_norm_le_const e

theorem generates (a : Models τ F (fun z => (sample z : ℂ)) x) (h : Uniform τ F)
    (S : StarSubalgebra ℂ A) (hx : x ∈ S) (g : D) : F g ∈ close τ S := by
  intro ε he
  let u : C(SemicircleInterval, ℂ) :=
    ⟨fun t => g (phase t.val), (g.continuous.comp continuous_phase).comp continuous_subtype_val⟩
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := Metric.mem_closure_iff.mp
    (intervalComplexPolynomial_dense PUnit.{1} u) (ε/2) (half_pos he)
  refine ⟨Polynomial.aeval x p, ?_, ?_⟩
  · clear hp
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C]
      exact S.mul_mem (S.algebraMap_mem c) (S.pow_mem hx n)
  · apply lt_of_le_of_lt _ (half_lt_self he)
    apply estimate ((CirclePolynomial.eval a p).sub (CircleModel.continuous τ F g)) h
      (half_pos he).le
    intro z
    let t : SemicircleInterval := ⟨sample z, semicircleQuantileReal_bounds _⟩
    have e : u t = g z := by change g (phase (sample z)) = _; rw [inverse]
    rw [dist_comm, dist_eq_norm] at hp
    have v := ((intervalComplexPolynomial p - u).norm_coe_le_norm t).trans hp.le
    rw [ContinuousMap.sub_apply, e, intervalComplexPolynomial_apply] at v
    exact v

theorem exists_standard (h : Uniform τ F) (c : WickLimit.Complete τ) :
    ∃ x : A, IsSelfAdjoint x ∧ Standard τ.positiveMap.toLinearMap x ∧
      (∀ S : StarSubalgebra ℂ A, (∀ g, F g ∈ close τ S) → x ∈ close τ S) ∧
      ∀ S : StarSubalgebra ℂ A, x ∈ S → ∀ g, F g ∈ close τ S := by
  obtain ⟨x,a,_⟩ := exists_real τ F h c sample distribution.measurable 2 (by norm_num)
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_le]; exact semicircleQuantileReal_bounds _)
  exact ⟨x,CirclePolynomial.real a h,CirclePolynomial.standard a h distribution,
    a.belongs, generates a h⟩

end
end Microstates.SampleGenerator
