import Microstates.WickHaar

namespace Microstates.WickRecover
open CStarAbsorption WickChain WickCalculus SemicirclePhase MeasureTheory
open scoped ComplexOrder
noncomputable section

theorem approximate {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(UnitAddCircle, ℂ), (∫ z : UnitAddCircle, ‖(sample z : ℂ) - f z‖ ^ 2) ≤ ε := by
  have hm : MemLp (fun z : UnitAddCircle => (sample z : ℂ)) (ENNReal.ofReal 2) volume := by
    apply MemLp.of_bound (Complex.continuous_ofReal.measurable.comp
      distribution.measurable).aestronglyMeasurable 2
    apply Filter.Eventually.of_forall
    intro z
    rw [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact semicircleQuantileReal_bounds _
  obtain ⟨g,hg,_⟩ := hm.exists_boundedContinuous_integral_rpow_sub_le (by norm_num) hε
  exact ⟨g.toContinuousMap, by simpa only [Real.rpow_two] using hg⟩

variable {A : Type} [CStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {x : A}

theorem error (sa : IsSelfAdjoint x) (h : ‖x‖ ≤ 2) (hw : Standard τ.positiveMap.toLinearMap x)
    (f : C(UnitAddCircle, ℂ)) :
    (τ.positiveMap (star (x - circle sa h f) * (x - circle sa h f))).re =
      ∫ z : UnitAddCircle, ‖(sample z : ℂ) - f z‖ ^ 2 := by
  let g : C(ℝ, ℂ) := ⟨fun t => (t : ℂ) - f (phase t),
    Complex.continuous_ofReal.sub (f.continuous.comp continuous_phase)⟩
  have e : x - circle sa h f = calcHom sa h (g.restrict (Set.Icc (-2 : ℝ) 2)) := by
    let k : C(SemicircleInterval, ℂ) := ⟨fun z => f (phase z.val),
      (f.continuous.comp continuous_phase).comp continuous_subtype_val⟩
    change x - calcHom sa h k = calcHom sa h (semicircleComplexCoordinate - k)
    rw [map_sub, coordinate]
  rw [e, ← map_star, ← map_mul, vacuum τ sa h hw]
  change (vacuumFunctional (semicircularComplexCalculus PUnit.{1}
    ((star g * g).restrict (Set.Icc (-2 : ℝ) 2)))).re = _
  rw [semicircularComplexCalculus_vacuum_restrict, ← distribution.map_eq,
    integral_map distribution.measurable.aemeasurable (star g * g).continuous.aestronglyMeasurable]
  have pt (z : UnitAddCircle) :
      (star g * g) (sample z) = ((‖(sample z : ℂ) - f z‖ ^ 2 : ℝ) : ℂ) := by
    rw [ContinuousMap.mul_apply, ContinuousMap.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    change ((‖(sample z : ℂ) - f (phase (sample z))‖ ^ 2 : ℝ) : ℂ) = _
    rw [inverse]
  simp_rw [pt]
  rw [integral_complex_ofReal, Complex.ofReal_re]

theorem recover (sa : IsSelfAdjoint x) (h : ‖x‖ ≤ 2) (hw : Standard τ.positiveMap.toLinearMap x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(UnitAddCircle, ℂ),
      (τ.positiveMap (star (x - circle sa h f) * (x - circle sa h f))).re < ε := by
  obtain ⟨f,hf⟩ := approximate (half_pos hε)
  exact ⟨f, by rw [error τ sa h hw]; exact hf.trans_lt (half_lt_self hε)⟩

end
end Microstates.WickRecover
