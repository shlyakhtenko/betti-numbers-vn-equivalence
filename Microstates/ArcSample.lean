import Microstates.ArcProjection

namespace Microstates.ArcSample
open CStarAbsorption CircleCauchy CircleModel WeightedArcs MeasureTheory Filter ArcProjection
open scoped ComplexOrder Classical
noncomputable section
variable {I A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {F : D →⋆ₐ[ℂ] A}

def draw (w a : I → ℝ) (i : I) (z : UnitAddCircle) :=
  semicircleQuantileReal ((coord z - a i) / w i)

def signal [Fintype I] (w a : I → ℝ) (z : UnitAddCircle) : ℝ :=
  ∑ i, if coord z ∈ tile w a i then Real.sqrt (w i) * draw w a i z else 0

variable {w a : I → ℝ}

theorem value [Fintype I] (part : ∀ z, ∃! i, coord z ∈ tile w a i)
    {i : I} {z : UnitAddCircle} (hi : coord z ∈ tile w a i) :
    signal w a z = Real.sqrt (w i) * draw w a i z := by
  unfold signal
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ ne
    exact if_neg (fun hj => ne ((part z).unique hj hi))
  · simp

theorem exists_signal [Fintype I] (h : Uniform τ F) (c : WickLimit.Complete τ)
    (part : ∀ z, ∃! i, coord z ∈ tile w a i)
    (b : ∀ i, 0 ≤ a i ∧ a i + w i ≤ 1) :
    ∃ x, Models τ F (fun z => (signal w a z : ℂ)) x := by
  have m : Measurable coord := SemicirclePhase.uniform.measurable
  have meas : Measurable (signal w a) := by
    unfold signal
    apply Finset.measurable_sum
    intro i _
    apply Measurable.ite (m (show MeasurableSet (tile w a i) from measurableSet_Ioc))
    · exact measurable_const.mul (semicircleQuantileReal_continuous.measurable.comp
        ((m.sub measurable_const).div_const _))
    · exact measurable_const
  obtain ⟨x,hx,_⟩ := exists_real τ F h c _ meas 2 (by norm_num) (by
    refine .of_forall fun z => ?_
    obtain ⟨i,hi,_⟩ := part z
    rw [value part hi,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    have r : Real.sqrt (w i) ≤ 1 := by
      rw [Real.sqrt_le_iff]; constructor <;> nlinarith [(b i).1,(b i).2]
    exact (mul_le_of_le_one_left (norm_nonneg _) r).trans
      (by rw [Real.norm_eq_abs,abs_le]; exact semicircleQuantileReal_bounds _))
  exact ⟨x,hx⟩

theorem law (hw : ∀ i, 0 < w i) (b : ∀ i, 0 ≤ a i ∧ a i + w i ≤ 1)
    (i : I) (p : Polynomial ℂ) :
    (∫ z : UnitAddCircle, flag w a i z * p.eval (draw w a i z : ℂ)) =
      (w i) • vacuumFunctional (Polynomial.aeval (semicircularOperator PUnit.{1}) p) := by
  let f := fun t : ℝ => p.eval (t : ℂ)
  have m : Continuous f := by unfold f; fun_prop
  have e := integrate (b i).1 (hw i) (b i).2 (f ∘ semicircleQuantileReal)
    (m.comp semicircleQuantileReal_continuous).measurable
  rw [polynomial_vacuum_semicircleMeasure, ← semicircleQuantileReal_map,
    integral_map semicircleQuantileReal_continuous.aemeasurable m.aestronglyMeasurable]
  refine Eq.trans ?_ e
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  by_cases hz : coord z ∈ tile w a i <;>
    simp [flag,hz,← show tile w a i = Set.Ioc (a i) (a i + w i) from rfl,
      Set.indicator,draw,f]

end
end Microstates.ArcSample
