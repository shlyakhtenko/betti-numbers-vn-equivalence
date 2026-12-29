import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scalar Gaussian overlap in Lemma 2.7

Given a real Gaussian process that is additive almost everywhere and whose one-dimensional
marginals have the prescribed variances, the subgraphs of normalized squared exponential
vectors have the overlap required in Section 2. This calculation is independent of the
subsequent realization of the projection in a semifinite crossed product.
-/

open MeasureTheory ProbabilityTheory

namespace Microstates.Overlap

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The expected length of the intersection of two subgraph fibers. -/
noncomputable def overlap (μ : Measure Ω) (v w : Ω → ℝ) : ℝ :=
  ∫ ω, min (v ω ^ 2) (w ω ^ 2) ∂μ

/-- Pointwise form of the quadratic estimate used to bound the lost overlap. -/
private theorem quadratic (a b t : ℝ) :
    4 * (a * b) ≤
      (2 + t ^ 2 - 2 * t) * (a ^ 2 + b ^ 2) + 4 * t * min (a ^ 2) (b ^ 2) := by
  rcases le_total (a ^ 2) (b ^ 2) with h | h
  · rw [min_eq_left h]
    linarith only [sq_nonneg (b - a - t * b), sq_nonneg (b - a - t * a)]
  · rw [min_eq_right h]
    linarith only [sq_nonneg (a - b - t * a), sq_nonneg (a - b - t * b)]

/-- Two nonnegative unit vectors with inner product `exp (-ψ)` have squared densities
whose overlap `q` satisfies both bounds of Lemma 2.7. -/
theorem overlap_bounds {v w : Ω → ℝ} {ψ : ℝ}
    (hv : ∀ ω, 0 ≤ v ω) (hw : ∀ ω, 0 ≤ w ω)
    (hv2 : ∫ ω, v ω ^ 2 ∂μ = 1) (hw2 : ∫ ω, w ω ^ 2 ∂μ = 1)
    (hvw : ∫ ω, v ω * w ω ∂μ = Real.exp (-ψ)) :
    1 - Real.exp (-ψ) ≤ 1 - overlap μ v w ∧
    1 - overlap μ v w ≤ Real.sqrt (2 * ψ) := by
  have iv : Integrable (fun ω ↦ v ω ^ 2) μ := .of_integral_ne_zero (by rw [hv2]; exact one_ne_zero)
  have iw : Integrable (fun ω ↦ w ω ^ 2) μ := .of_integral_ne_zero (by rw [hw2]; exact one_ne_zero)
  have ivw : Integrable (fun ω ↦ v ω * w ω) μ :=
    .of_integral_ne_zero (by rw [hvw]; exact Real.exp_ne_zero _)
  have iq : Integrable (fun ω ↦ min (v ω ^ 2) (w ω ^ 2)) μ := iv.inf iw
  constructor
  · apply sub_le_sub_left
    rw [← hvw]
    apply integral_mono iq ivw
    intro ω
    rcases le_total (v ω) (w ω) with h | h
    · exact (min_le_left _ _).trans (by rw [sq]; exact mul_le_mul_of_nonneg_left h (hv ω))
    · exact (min_le_right _ _).trans (by rw [sq]; exact mul_le_mul_of_nonneg_right h (hw ω))
  · let t := 1 - overlap μ v w
    have i₁ := (iv.fun_add iw).const_mul (2 + t ^ 2 - 2 * t)
    have i₂ := iq.const_mul (4 * t)
    have h := integral_mono (ivw.const_mul 4) (i₁.fun_add i₂) (fun ω ↦ quadratic (v ω) (w ω) t)
    rw [integral_add i₁ i₂, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add iv iw, hv2, hw2, hvw] at h
    unfold t overlap at *
    exact le_trans (le_abs_self _) <| Real.abs_le_sqrt <| by
      linarith only [h, Real.add_one_le_exp (-ψ)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Guichardet's positive normalized exponential vector. -/
noncomputable def vector (W : H → Ω → ℝ) (x : H) (ω : Ω) : ℝ :=
  Real.exp (W x ω - ‖x‖ ^ 2)

variable {W : H → Ω → ℝ}
  (hadd : ∀ x y, ∀ᵐ ω ∂μ, W (x + y) ω = W x ω + W y ω)
  (hlaw : ∀ x, μ.map (W x) = gaussianReal 0 (‖x‖₊ ^ 2))

include hadd hlaw

/-- The Gram matrix calculation, using the Gaussian moment-generating function. -/
theorem vector_gram (x y : H) :
    ∫ ω, vector W x ω * vector W y ω ∂μ = Real.exp (-(‖x - y‖ ^ 2) / 2) := by
  have hmgf := mgf_gaussianReal (hlaw (x + y)) 1
  simp [mgf] at hmgf
  calc
    _ = ∫ ω, Real.exp (-(‖x‖ ^ 2) - ‖y‖ ^ 2) * Real.exp (W (x + y) ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hadd x y] with ω hω
      simp only [vector, ← Real.exp_add, hω]
      congr 1
      ring
    _ = _ := by
      rw [integral_const_mul, hmgf, ← Real.exp_add]
      congr 1
      linarith only [parallelogram_law_with_norm ℝ x y]

/-- In particular these vectors have unit second moment. -/
theorem vector_unit (x : H) : ∫ ω, vector W x ω ^ 2 ∂μ = 1 := by
  simpa [sq] using vector_gram hadd hlaw x x

/-- The overlap bounds for the two subgraphs in the proof of Lemma 2.7.
Take `x = ξ`, `y = π(g) ξ`; the squared displacement is then `‖x - y‖ ^ 2`. -/
theorem gaussian_overlap (x y : H) :
    let q := overlap μ (vector W (Real.sqrt 2 • x)) (vector W (Real.sqrt 2 • y))
    1 - Real.exp (-(‖x - y‖ ^ 2)) ≤ 1 - q ∧
    1 - q ≤ Real.sqrt (2 * ‖x - y‖ ^ 2) := by
  apply overlap_bounds (v := vector W (Real.sqrt 2 • x)) (w := vector W (Real.sqrt 2 • y))
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    (vector_unit hadd hlaw _) (vector_unit hadd hlaw _)
  rw [vector_gram hadd hlaw, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

omit hadd hlaw

open scoped ENNReal symmDiff

/-- A subgraph representing the density `v²`, with open vertical intervals. -/
def subgraph (v : Ω → ℝ) : Set (Ω × ℝ) := regionBetween 0 (fun ω ↦ v ω ^ 2) Set.univ

theorem measurableSet_subgraph {v : Ω → ℝ} (hv : Measurable v) :
    MeasurableSet (subgraph v) :=
  measurableSet_regionBetween measurable_zero (hv.pow_const _) MeasurableSet.univ

variable [SigmaFinite μ]

/-- The product measure of the two subgraphs' intersection gives precisely `overlap`. -/
theorem subgraph_inter {v w : Ω → ℝ}
    (iv : Integrable (fun ω ↦ v ω ^ 2) μ) (iw : Integrable (fun ω ↦ w ω ^ 2) μ) :
    μ.prod volume (subgraph v ∩ subgraph w) = ENNReal.ofReal (overlap μ v w) := by
  let h := fun ω ↦ min (v ω ^ 2) (w ω ^ 2)
  have ih : Integrable h μ := iv.inf iw
  have he : subgraph v ∩ subgraph w = regionBetween 0 h Set.univ := by
    ext z
    simp only [subgraph, h, regionBetween, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioo,
      lt_min_iff]
    tauto
  rw [he, volume_regionBetween_eq_integral (f := (0 : Ω → ℝ))
      (integrable_zero _ _ _).integrableOn
      ih.integrableOn MeasurableSet.univ (fun ω _ ↦ le_min (sq_nonneg _) (sq_nonneg _))]
  simp [overlap, h]

/-- The expected length of a subgraph with unit second moment is one. -/
theorem subgraph_measure {v : Ω → ℝ} (hv : ∫ ω, v ω ^ 2 ∂μ = 1) :
    μ.prod volume (subgraph v) = 1 := by
  have iv : Integrable (fun ω ↦ v ω ^ 2) μ := .of_integral_ne_zero (by rw [hv]; exact one_ne_zero)
  simpa [overlap, hv] using subgraph_inter iv iv

/-- Half the measure of the symmetric difference equals the lost overlap. -/
theorem subgraph_loss {v w : Ω → ℝ} (hv : Measurable v) (hw : Measurable w)
    (hv2 : ∫ ω, v ω ^ 2 ∂μ = 1) (hw2 : ∫ ω, w ω ^ 2 ∂μ = 1) :
    (μ.prod volume).real (subgraph v ∆ subgraph w) / 2 = 1 - overlap μ v w := by
  have iv : Integrable (fun ω ↦ v ω ^ 2) μ := .of_integral_ne_zero (by rw [hv2]; exact one_ne_zero)
  have iw : Integrable (fun ω ↦ w ω ^ 2) μ := .of_integral_ne_zero (by rw [hw2]; exact one_ne_zero)
  have fv : μ.prod volume (subgraph v) ≠ ∞ := by simp [subgraph_measure hv2]
  have fw : μ.prod volume (subgraph w) ≠ ∞ := by simp [subgraph_measure hw2]
  have mv := measurableSet_subgraph hv
  have mw := measurableSet_subgraph hw
  have eq₁ := measureReal_inter_add_diff mw fv
  have eq₂ := measureReal_inter_add_diff mv fw
  rw [Set.inter_comm] at eq₂
  have hq : 0 ≤ overlap μ v w := integral_nonneg fun ω ↦ le_min (sq_nonneg _) (sq_nonneg _)
  rw [measureReal_symmDiff_eq mv mw fv fw]
  simp only [Measure.real, subgraph_measure hv2, subgraph_measure hw2, subgraph_inter iv iw,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hq] at eq₁ eq₂ ⊢
  linarith

include hadd hlaw

/-- Lemma 2.7 on the product measure space, before passing to the crossed product.
The symmetric difference is the squared distance between the two indicator functions. -/
theorem gaussian_subgraph_displacement (hmeas : ∀ z, Measurable (W z)) (x y : H) :
    let p := fun z ↦ subgraph (vector W (Real.sqrt 2 • z))
    let d := (μ.prod volume).real (p x ∆ p y) / 2
    1 - Real.exp (-(‖x - y‖ ^ 2)) ≤ d ∧ d ≤ Real.sqrt (2 * ‖x - y‖ ^ 2) := by
  have hvec : ∀ z, Measurable (vector W z) := fun z ↦
    ((hmeas z).sub measurable_const).exp
  dsimp only
  rw [subgraph_loss (hvec _) (hvec _) (vector_unit hadd hlaw _) (vector_unit hadd hlaw _)]
  exact gaussian_overlap hadd hlaw x y

end Microstates.Overlap
