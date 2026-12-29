import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Asymptotics.Defs

/-!
# The scalar estimates completing the proof of Theorem 3.1

Here r(g) denotes the squared norm of the cocycle. The stochastic inputs
are squared-error identities from the free Itô isometry. The passage from
individual rows to the sum, the integrability of the weighted series and
the linear bounds in time are deterministic.
-/

namespace Microstates.RotationEstimate

open MeasureTheory Set Filter Asymptotics
open scoped Topology

noncomputable section
variable {G : Type*} {μ r : G → ℝ} {F : Finset G} {K t : ℝ}

/-- Squared distance to the scalars at time s for squared cocycle norm a. -/
def defect (a s : ℝ) := 1 - Real.exp (-(s * a))

theorem defect_nonneg {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) : 0 ≤ defect a s :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs ha)))

theorem defect_le (a s : ℝ) : defect a s ≤ s * a :=
  sub_le_comm.mp (Real.one_sub_le_exp_neg (s * a))

/-- The weighted series in the scalar Jones estimate. -/
def weighted (μ r : G → ℝ) (s : ℝ) := ∑' h, μ h * defect (r h) s

theorem summable (hs : Summable μ) (hp : ∀ h, 0 ≤ μ h) (hr : ∀ h, 0 ≤ r h)
    (ht : 0 ≤ t) : Summable fun h => μ h * defect (r h) t := by
  refine .of_nonneg_of_le (fun h => mul_nonneg (hp h) (defect_nonneg (hr h) ht)) ?_ hs
  exact fun h => mul_le_of_le_one_right (hp h) (sub_le_self _ (Real.exp_pos _).le)

theorem continuousOn_weighted (hs : Summable μ) (hp : ∀ h, 0 ≤ μ h) (hr : ∀ h, 0 ≤ r h) :
    ContinuousOn (weighted μ r) (Ici 0) := by
  refine continuousOn_tsum (f := fun h s => μ h * defect (r h) s) ?_ hs ?_
  · intro h
    unfold defect
    fun_prop
  intro h s ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp h) (defect_nonneg (hr h) ht))]
  exact mul_le_of_le_one_right (hp h) (sub_le_self _ (Real.exp_pos _).le)

theorem integrable (hs : Summable μ) (hp : ∀ h, 0 ≤ μ h) (hr : ∀ h, 0 ≤ r h)
    (ht : 0 ≤ t) : IntervalIntegrable (weighted μ r) volume 0 t :=
  ContinuousOn.intervalIntegrable_of_Icc ht
    ((continuousOn_weighted hs hp hr).mono Icc_subset_Ici_self)

/-- Sum the individual squared-error identities. No countability of G is required. -/
theorem sum_ito {w : G → G → ℝ} (hs : ∀ g ∈ F, Summable (w g))
    (hp : ∀ g ∈ F, ∀ h, 0 ≤ w g h) (hr : ∀ h, 0 ≤ r h) (ht : 0 ≤ t)
    {ε : G → ℝ}
    (hito : ∀ g ∈ F, ε g ^ 2 = 2 * ∫ s in (0 : ℝ)..t, weighted (w g) r s) :
    ∑ g ∈ F, ε g ^ 2 =
      2 * ∫ s in (0 : ℝ)..t, weighted (fun h => ∑ g ∈ F, w g h) r s := by
  have hi : ∀ g ∈ F, IntervalIntegrable (weighted (w g) r) volume 0 t :=
    fun g hg => integrable (hs g hg) (hp g hg) hr ht
  rw [Finset.sum_congr rfl hito, ← Finset.mul_sum, ← intervalIntegral.integral_finsetSum hi]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro s hs'
  simp only [weighted, Finset.sum_mul]
  exact (Summable.tsum_finsetSum (f := fun g h => w g h * defect (r h) s)
    (fun g hg => summable (hs g hg) (hp g hg) hr hs'.1)).symm

/-- Integration of the scalar Jones estimate gives the quadratic bound with
the manuscript's constant. -/
theorem total_sq (hs : Summable μ) (hp : ∀ h, 0 ≤ μ h) (hr : ∀ h, 0 ≤ r h)
    (hK : 0 ≤ K) (hj : ∀ s ≥ 0, weighted μ r s ≤ K * ∑ g ∈ F, defect (r g) s)
    (ht : 0 ≤ t) {ε : G → ℝ}
    (hito : ∑ g ∈ F, ε g ^ 2 = 2 * ∫ s in (0 : ℝ)..t, weighted μ r s) :
    ∑ g ∈ F, ε g ^ 2 ≤ K * t ^ 2 * ∑ g ∈ F, r g := by
  rw [hito]
  calc
    _ ≤ 2 * ∫ s in (0 : ℝ)..t, K * (s * ∑ g ∈ F, r g) := by
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht
        (integrable hs hp hr ht) (Continuous.intervalIntegrable (by fun_prop) _ _) ?_) (by norm_num)
      intro s hs'
      refine (hj s hs'.1).trans (mul_le_mul_of_nonneg_left ?_ hK)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun g _ => defect_le _ _
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, integral_id]
      ring

theorem error_le (hs : Summable μ) (hp : ∀ h, 0 ≤ μ h) (hr : ∀ h, 0 ≤ r h)
    (hK : 0 ≤ K) (hj : ∀ s ≥ 0, weighted μ r s ≤ K * ∑ g ∈ F, defect (r g) s)
    (ht : 0 ≤ t) {ε : G → ℝ}
    (hito : ∑ g ∈ F, ε g ^ 2 = 2 * ∫ s in (0 : ℝ)..t, weighted μ r s)
    {g : G} (hg : g ∈ F) :
    ‖ε g‖ ≤ Real.sqrt (K * ∑ h ∈ F, r h) * t := by
  have hn : 0 ≤ ∑ h ∈ F, r h := Finset.sum_nonneg (fun h _ => hr h)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hK hn)]
  refine (Finset.single_le_sum (f := fun h => ε h ^ 2) (fun _ _ => sq_nonneg _) hg).trans ?_
  exact (total_sq hs hp hr hK hj ht hito).trans_eq (by ring)

theorem rotation_isBigO (hs : Summable μ) (hp : ∀ h, 0 ≤ μ h) (hr : ∀ h, 0 ≤ r h)
    (hK : 0 ≤ K) (hj : ∀ s ≥ 0, weighted μ r s ≤ K * ∑ g ∈ F, defect (r g) s)
    {ε : ℝ → G → ℝ}
    (hito : ∀ t ≥ 0, ∑ g ∈ F, ε t g ^ 2 = 2 * ∫ s in (0 : ℝ)..t, weighted μ r s)
    {g : G} (hg : g ∈ F) :
    (fun t => ε t g) =O[𝓝[>] (0 : ℝ)] (fun t => t) := by
  apply IsBigO.of_bound (Real.sqrt (K * ∑ h ∈ F, r h))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
  rw [Real.norm_eq_abs t, abs_of_nonneg ht']
  exact error_le hs hp hr hK hj ht' (hito t ht') hg

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {a : ℝ}

/-- The drift is the time integral of a unit vector times −a/2. -/
theorem drift_le (ha : 0 ≤ a) (ht : 0 ≤ t) {U : ℝ → H} (hu : ∀ s ≥ 0, ‖U s‖ = 1) :
    ‖(-(a / 2)) • (∫ s in (0 : ℝ)..t, U s)‖ ≤ a / 2 * t := by
  rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ a / 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : ‖∫ s in (0 : ℝ)..t, U s‖ ≤ 1 * |t - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ht]
    exact fun s hs => (hu s hs.1.le).le
  simpa only [one_mul, sub_zero, abs_of_nonneg ht] using h

omit [NormedSpace ℝ H] in
/-- The squared stochastic remainder equals a times the integrated squared
distance from the identity. -/
theorem remainder_sq (ha : 0 ≤ a) (ht : 0 ≤ t) {R : H}
    (hito : ‖R‖ ^ 2 = a * ∫ s in (0 : ℝ)..t, 2 * (1 - Real.exp (-(s * a) / 2))) :
    ‖R‖ ^ 2 ≤ a ^ 2 * t ^ 2 / 2 := by
  rw [hito]
  calc
    _ ≤ a * ∫ s in (0 : ℝ)..t, s * a := by
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_) ha
      intro s _
      rw [neg_div]
      linarith [Real.one_sub_le_exp_neg (s * a / 2)]
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_id]; ring

/-- Combine the drift, the first stochastic remainder and the change of Brownian
motion. The input from the Itô isometry is separate for each row. -/
theorem flow_isBigO {w : G → G → ℝ} (hs : ∀ g ∈ F, Summable (w g))
    (hp : ∀ g ∈ F, ∀ h, 0 ≤ w g h) (hr : ∀ h, 0 ≤ r h) (hK : 0 ≤ K)
    (hj : ∀ s ≥ 0, weighted (fun h => ∑ g ∈ F, w g h) r s ≤ K * ∑ g ∈ F, defect (r g) s)
    {g : G} (hg : g ∈ F) {U R : ℝ → H} {E : ℝ → G → H}
    (hu : ∀ s ≥ 0, ‖U s‖ = 1)
    (hrem : ∀ t ≥ 0, ‖R t‖ ^ 2 =
      r g * ∫ s in (0 : ℝ)..t, 2 * (1 - Real.exp (-(s * r g) / 2)))
    (hrot : ∀ t ≥ 0, ∀ i ∈ F, ‖E t i‖ ^ 2 = 2 * ∫ s in (0 : ℝ)..t, weighted (w i) r s) :
    (fun t => (-(r g / 2)) • (∫ s in (0 : ℝ)..t, U s) + R t + E t g)
      =O[𝓝[>] (0 : ℝ)] (fun t => t) := by
  apply IsBigO.of_bound (r g / 2 + r g + Real.sqrt (K * ∑ h ∈ F, r h))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
  have h₁ := drift_le (hr g) ht' hu
  have h₂ : ‖R t‖ ≤ r g * t := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hr g) ht')).mp
    rw [mul_pow]
    exact (remainder_sq (hr g) ht' (hrem t ht')).trans (half_le_self (by positivity))
  have hi := sum_ito hs hp hr ht' (ε := fun i => ‖E t i‖) (hrot t ht')
  have h₃ := error_le (summable_sum hs) (fun h => Finset.sum_nonneg (fun i hi => hp i hi h))
    hr hK hj ht' hi hg
  rw [norm_norm] at h₃
  rw [Real.norm_eq_abs t, abs_of_nonneg ht', add_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

end

end Microstates.RotationEstimate
