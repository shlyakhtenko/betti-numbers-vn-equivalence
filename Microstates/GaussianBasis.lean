import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Orthonormal

open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

/-!
# The orthonormal family of independent standard Gaussian coordinates

The coefficient index type is arbitrary. Each finite linear combination has the centered
Gaussian law with variance given by the squared Hilbert space norm.
-/

namespace Microstates.GaussianBasis

noncomputable section

/-- The product probability measure of standard real Gaussians. -/
abbrev μ (ι : Type*) := Measure.infinitePi (fun _ : ι ↦ gaussianReal 0 1)

variable {ι : Type*}

theorem eval_law (i : ι) : HasLaw (fun ω : ι → ℝ ↦ ω i) (gaussianReal 0 1) (μ ι) :=
  (measurePreserving_eval_infinitePi (fun _ : ι ↦ gaussianReal 0 1) i).hasLaw

theorem coord_memLp (i : ι) : MemLp (fun ω : ι → ℝ ↦ ω i) 2 (μ ι) :=
  (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
    (measurePreserving_eval_infinitePi (fun _ : ι ↦ gaussianReal 0 1) i)

/-- The coordinate random variable as a vector in the real Hilbert space. -/
def coord (i : ι) : Lp ℝ 2 (μ ι) := (coord_memLp i).toLp _

theorem coord_ae (i : ι) : ⇑(coord i) =ᵐ[μ ι] (fun ω ↦ ω i) :=
  (coord_memLp i).coeFn_toLp

theorem coord_map (i : ι) : (μ ι).map (coord i) = gaussianReal 0 1 :=
  (Measure.map_congr (coord_ae i)).trans (eval_law i).map_eq

theorem norm_sq_of_map (x : Lp ℝ 2 (μ ι)) {v : ℝ≥0}
    (h : (μ ι).map x = gaussianReal 0 v) : ‖x‖₊ ^ 2 = v := by
  apply NNReal.eq
  rw [NNReal.coe_pow, coe_nnnorm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hh := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (by fun_prop)] at hh
  simp only [integral_id_gaussianReal, sub_zero] at hh
  rw [← hh, ← h, integral_map (Lp.aestronglyMeasurable x).aemeasurable (by fun_prop)]
  simp only [Real.inner_apply, sq]

theorem orthonormal (ι : Type*) : Orthonormal ℝ (coord (ι := ι)) := by
  constructor
  · intro i
    have hi := congrArg (fun v : ℝ≥0 ↦ (v : ℝ)) (norm_sq_of_map _ (coord_map i))
    simp only [NNReal.coe_pow, coe_nnnorm, NNReal.coe_one] at hi
    nlinarith [norm_nonneg (coord i)]
  · intro i j hij
    have h : iIndepFun (fun i (ω : ι → ℝ) ↦ ω i) (μ ι) :=
      iIndepFun_infinitePi (X := fun (_ : ι) (x : ℝ) ↦ x)
        (P := fun _ : ι ↦ gaussianReal 0 1) (fun _ ↦ measurable_id)
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans
      (((h.indepFun hij).integral_mul_eq_mul_integral
        (coord_memLp i).aestronglyMeasurable (coord_memLp j).aestronglyMeasurable).trans ?_)
    · filter_upwards [coord_ae i, coord_ae j] with ω hi hj
      rw [Real.inner_apply, hi, hj]
      rfl
    · rw [(eval_law i).integral_eq, integral_id_gaussianReal, zero_mul]

theorem sum_eval_map (s : Finset ι) (c : ι → ℝ) :
    (μ ι).map (∑ i ∈ s, fun ω : ι → ℝ ↦ c i * ω i) =
      gaussianReal 0 (∑ i ∈ s, (⟨c i ^ 2, sq_nonneg _⟩ : ℝ≥0)) := by
  classical
  let X : ι → (ι → ℝ) → ℝ := fun i ω ↦ c i * ω i
  have hX : iIndepFun X (μ ι) :=
    iIndepFun_infinitePi (X := fun i (x : ℝ) ↦ c i * x)
      (P := fun _ : ι ↦ gaussianReal 0 1) (by fun_prop)
  have hlaw (i : ι) : (μ ι).map (X i) = gaussianReal 0 ⟨c i ^ 2, sq_nonneg _⟩ := by
    simpa only [mul_zero, mul_one] using (gaussianReal_const_mul (eval_law i) (c i)).map_eq
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, gaussianReal_zero_var]
    change (μ ι).map (fun _ ↦ (0 : ℝ)) = _
    rw [Measure.map_const, measure_univ, one_smul]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hind := (hX.indepFun_finsetSum_of_notMem (by unfold X; fun_prop) hi).symm
    simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun hind (hlaw i) ih

theorem sum_coord_ae (s : Finset ι) (c : ι → ℝ) :
    ⇑(∑ i ∈ s, c i • coord i) =ᵐ[μ ι] (∑ i ∈ s, fun ω ↦ c i * ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [Lp.coeFn_smul (c i) (coord i), coord_ae i, ih] with ω h₁ h₂ h₃
    rw [Pi.add_apply, h₁, Pi.smul_apply, smul_eq_mul, h₂, h₃]
    rfl

theorem sum_coord_map (s : Finset ι) (c : ι → ℝ) :
    (μ ι).map (∑ i ∈ s, c i • coord i : Lp ℝ 2 (μ ι)) =
      gaussianReal 0 (‖∑ i ∈ s, c i • coord i‖₊ ^ 2) := by
  have h := (Measure.map_congr (sum_coord_ae s c)).trans (sum_eval_map s c)
  rw [norm_sq_of_map _ h]
  exact h

theorem map_of_mem_span {x : Lp ℝ 2 (μ ι)}
    (hx : x ∈ Submodule.span ℝ (Set.range coord)) :
    (μ ι).map x = gaussianReal 0 (‖x‖₊ ^ 2) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  exact sum_coord_map c.support c

end

end Microstates.GaussianBasis
