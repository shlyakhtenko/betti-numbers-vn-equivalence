import Microstates.Overlap
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Extension of the Gaussian laws from a dense subspace

Continuity into L² gives convergence in distribution. The Gaussian characteristic
function is continuous in the prescribed variance, so the laws pass to the limit,
including at the zero vector. Choosing the measurable L² representatives gives
the precise hypotheses for the subgraph argument in Lemma 2.7.
-/

namespace Microstates.GaussianLimit

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal symmDiff

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (W : H →ₗᵢ[ℝ] Lp ℝ 2 μ)

/-- The measurable representative of the random variable indexed by h. -/
noncomputable def process (h : H) : Ω → ℝ := W h

theorem measurable (h : H) : Measurable (process W h) :=
  (Lp.stronglyMeasurable (W h)).measurable

/-- The null set may depend on the pair of vectors. -/
theorem add_ae (x y : H) :
    ∀ᵐ ω ∂μ, process W (x + y) ω = process W x ω + process W y ω := by
  unfold process
  rw [map_add]
  exact Lp.coeFn_add (W x) (W y)

variable [IsProbabilityMeasure μ]

/-- The characteristic functions of the L² representatives vary continuously
along every convergent sequence of vectors. -/
theorem tendsto_charFun {u : ℕ → H} {x : H} (hu : Tendsto u atTop (𝓝 x)) (t : ℝ) :
    Tendsto (fun n => charFun (μ.map (W (u n))) t) atTop (𝓝 (charFun (μ.map (W x)) t)) := by
  have hL : Tendsto (fun n => W (u n)) atTop (𝓝 (W x)) := (W.continuous.tendsto x).comp hu
  have hd := (tendstoInMeasure_of_tendsto_Lp hL).tendstoInDistribution
    (fun n => (measurable W (u n)).aemeasurable)
  exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hd.tendsto t

/-- Having the centered Gaussian law with variance equal to the squared norm
is a closed condition on the index vector. -/
theorem isClosed_law : IsClosed {h : H | μ.map (W h) = gaussianReal 0 (‖h‖₊ ^ 2)} := by
  refine IsSeqClosed.isClosed fun u x hu hx => ?_
  change ∀ n, μ.map (W (u n)) = gaussianReal 0 (‖u n‖₊ ^ 2) at hu
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h := tendsto_charFun W hx t
  simp_rw [hu] at h
  have hc : Continuous fun y : H => charFun (gaussianReal 0 (‖y‖₊ ^ 2)) t := by
    simp only [charFun_gaussianReal]
    fun_prop
  exact tendsto_nhds_unique h ((hc.tendsto x).comp hx)

theorem law_of_dense {s : Set H} (hs : Dense s)
    (hlaw : ∀ h ∈ s, μ.map (W h) = gaussianReal 0 (‖h‖₊ ^ 2)) (x : H) :
    μ.map (W x) = gaussianReal 0 (‖x‖₊ ^ 2) :=
  hs.induction hlaw (isClosed_law W) x

theorem exists_process {s : Set H} (hs : Dense (Submodule.span ℝ s : Set H))
    (hlaw : ∀ h ∈ Submodule.span ℝ s, μ.map (W h) = gaussianReal 0 (‖h‖₊ ^ 2)) :
    ∃ Z : H → Ω → ℝ, (∀ x y, ∀ᵐ ω ∂μ, Z (x + y) ω = Z x ω + Z y ω) ∧
      (∀ x, μ.map (Z x) = gaussianReal 0 (‖x‖₊ ^ 2)) ∧ ∀ x, Measurable (Z x) :=
  ⟨process W, add_ae W, law_of_dense W hs hlaw, measurable W⟩

/-- The normalized subgraphs for the extended process realize the displacement
bounds directly from the Gaussian laws on the dense set. -/
theorem displacement {s : Set H} (hs : Dense s)
    (hlaw : ∀ h ∈ s, μ.map (W h) = gaussianReal 0 (‖h‖₊ ^ 2)) (x y : H) :
    let p := fun z => Overlap.subgraph (Overlap.vector (process W) (Real.sqrt 2 • z))
    let d := (μ.prod volume).real (p x ∆ p y) / 2
    1 - Real.exp (-(‖x - y‖ ^ 2)) ≤ d ∧ d ≤ Real.sqrt (2 * ‖x - y‖ ^ 2) :=
  Overlap.gaussian_subgraph_displacement (add_ae W) (law_of_dense W hs hlaw) (measurable W) x y

end Microstates.GaussianLimit
