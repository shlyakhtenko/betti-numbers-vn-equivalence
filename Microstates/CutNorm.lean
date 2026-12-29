import Microstates.DiagonalCut
import Microstates.CutAction

/-!
# Strong measurability and integrated norm of diagonal cuts

For a measurable set S k at each group coordinate k, the cut at ω keeps exactly
the coordinates with ω ∈ S k. Tonelli's theorem gives the integrated squared norm
when all these sets have the same finite measure. The ambient measure may be infinite.
-/

namespace Microstates.CutNorm

open Complementation MeasureTheory Filter DiagonalCut
open scoped ENNReal Topology

noncomputable section
variable {G Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : G → Set Ω}

/-- Diagonal field for an arbitrary family of cuts. -/
def cut (S : G → Set Ω) (F : Type*) (ω : Ω) := projection F {k | ω ∈ S k}

variable [Countable G] (hs : ∀ k, MeasurableSet (S k))

include hs in
theorem stronglyMeasurable_mask (x : GroupHilbert G) :
    StronglyMeasurable (fun ω => mask {k | ω ∈ S k} x) := by
  let f (k : G) := (S k).indicator (fun _ => x k • groupDelta k)
  have hf (k : G) : StronglyMeasurable (f k) := stronglyMeasurable_const.indicator (hs k)
  refine stronglyMeasurable_of_tendsto (atTop : Filter (Finset G))
    (f := fun s ω => ∑ k ∈ s, f k ω)
    (fun s => s.stronglyMeasurable_fun_sum fun k _ => hf k) (tendsto_pi_nhds.mpr ?_)
  intro ω
  change HasSum (fun k => f k ω) (mask {k | ω ∈ S k} x)
  refine (groupHilbert_hasSum _).congr_fun fun k => ?_
  by_cases h : ω ∈ S k <;> simp [f, h, mask_apply]

variable {F : Type*} [Fintype F]
local notation "W" => PiLp 2 (fun _ : F => GroupHilbert G)

include hs in
theorem stronglyMeasurable_cut (x : W) :
    StronglyMeasurable (fun ω => cut S F ω x) := by
  classical
  let J (i : F) := ContinuousLinearMap.adjoint
    (PiLp.proj 2 (𝕜 := ℂ) (fun _ : F => GroupHilbert G) i)
  have he : (fun ω => cut S F ω x) =
      fun ω => ∑ i, J i (mask {k | ω ∈ S k} (x i)) := by
    funext ω
    simp only [J, Blocks.adjoint_proj_apply]
    exact (Blocks.sum_single (cut S F ω x)).symm
  rw [he]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (J i).continuous.comp_stronglyMeasurable (stronglyMeasurable_mask hs (x i))

include hs in
/-- The row-wise Tonelli formula, before imposing constant mass. -/
theorem mask_lintegral (μ : Measure Ω) (x : GroupHilbert G) :
    ∫⁻ ω, ENNReal.ofReal (‖mask {k | ω ∈ S k} x‖ ^ 2) ∂μ =
      ∑' k, ENNReal.ofReal (‖x k‖ ^ 2) * μ (S k) := by
  let f (k : G) := (S k).indicator (fun _ => ENNReal.ofReal (‖x k‖ ^ 2))
  have hf (k : G) : Measurable (f k) := measurable_const.indicator (hs k)
  have h (ω : Ω) : ENNReal.ofReal (‖mask {k | ω ∈ S k} x‖ ^ 2) = ∑' k, f k ω := by
    have hr := Regular.square_sum (mask {k | ω ∈ S k} x)
    rw [← hr.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hr.summable]
    apply tsum_congr
    intro k
    by_cases hk : ω ∈ S k <;> simp [f, hk, mask_apply]
  simp_rw [h]
  rw [lintegral_tsum (fun k => (hf k).aemeasurable)]
  exact tsum_congr fun k => lintegral_indicator_const (hs k) _

variable [Group G] {c : ℝ} (hf : ∀ k, μ (S k) ≠ ∞) (hm : ∀ k, μ.real (S k) = c)

include hs hf hm in
theorem mask_norm (x : GroupHilbert G) :
    Integrable (fun ω => ‖mask {k | ω ∈ S k} x‖ ^ 2) μ ∧
    (∫ ω, ‖mask {k | ω ∈ S k} x‖ ^ 2 ∂μ) = c * ‖x‖ ^ 2 := by
  have hμ (k : G) : μ (S k) = ENNReal.ofReal c := by
    rw [← hm k, Measure.real, ENNReal.ofReal_toReal (hf k)]
  have h := mask_lintegral hs μ x
  simp_rw [hμ] at h
  have hr := Regular.square_sum x
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
    hr.summable, hr.tsum_eq] at h
  have hn : 0 ≤ᵐ[μ] (fun ω => ‖mask {k | ω ∈ S k} x‖ ^ 2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  have ha : AEStronglyMeasurable (fun ω => ‖mask {k | ω ∈ S k} x‖ ^ 2) μ :=
    ((stronglyMeasurable_mask hs x).norm.measurable.pow_const _).aestronglyMeasurable
  refine ⟨⟨ha, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩, ?_⟩
  · rw [h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · have hc : 0 ≤ c := (hm 1) ▸ measureReal_nonneg
    rw [integral_eq_lintegral_of_nonneg_ae hn ha, h, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hc, mul_comm]

include hs hf hm in
/-- Constant finite mass c gives a factor of c in the squared norm. -/
theorem cut_norm (x : W) :
    MemLp (fun ω => cut S F ω x) 2 μ ∧
      (∫ ω, ‖cut S F ω x‖ ^ 2 ∂μ) = c * ‖x‖ ^ 2 := by
  have hi (i : F) : Integrable (fun ω => ‖cut S F ω x i‖ ^ 2) μ :=
    (mask_norm hs hf hm (x i)).1
  rw [memLp_two_iff_integrable_sq_norm (stronglyMeasurable_cut hs x).aestronglyMeasurable]
  simp only [PiLp.norm_sq_eq_of_L2]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (mask_norm hs hf hm (x i)).2

variable (a : CutAction.Data G Ω)

/-- Unit-mass cuts attached to the action. -/
def diag (F : Type*) [Fintype F] (ω : Ω) := cut a.S F ω

theorem stronglyMeasurable_diag (x : W) :
    StronglyMeasurable (fun ω => diag a F ω x) :=
  stronglyMeasurable_cut a.meas x

theorem diag_memLp (x : W) : MemLp (fun ω => diag a F ω x) 2 a.μ :=
  (cut_norm a.meas a.finite (c := 1) (fun k => by simp [Measure.real, a.mass]) x).1

theorem diag_norm (x : W) : (∫ ω, ‖diag a F ω x‖ ^ 2 ∂a.μ) = ‖x‖ ^ 2 := by
  exact (cut_norm a.meas a.finite (c := 1) (fun k => by simp [Measure.real, a.mass]) x).2.trans
    (one_mul _)

/-- A translated cut minus the original one has mass 1 − q_g. -/
theorem diff_norm (g : G) (x : W) :
    MemLp (fun ω => cut (fun k => a.S (g⁻¹ * k) \ a.S k) F ω x) 2 a.μ ∧
    (∫ ω, ‖cut (fun k => a.S (g⁻¹ * k) \ a.S k) F ω x‖ ^ 2 ∂a.μ) =
      (1 - a.q g) * ‖x‖ ^ 2 := by
  exact cut_norm (fun k => (a.meas _).diff (a.meas k))
    (fun k => ne_top_of_le_ne_top (a.finite _) (measure_mono Set.diff_subset)) (a.diff g) x

end

end Microstates.CutNorm
