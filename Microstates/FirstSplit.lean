import Microstates.HoldingLaw

/-! Conditioning on the time and the label of the first split. -/
namespace Microstates.FirstSplit
open Complementation FreeComplements CocycleRates HoldingLaw MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G J : Type*} [Group G] [Fintype J] (c : J → G → GroupHilbert G)

def atom (g : G) (t : ℝ) := ENNReal.ofReal (survival (‖vec c g‖ ^ 2) t)

def step (g : G) (f : G → ℝ → ℝ≥0∞) (t : ℝ) :=
  ∫⁻ s in Ioc 0 t, atom c g (t - s) *
    ∑' h, ENNReal.ofReal (row c g h) * f h s

omit [Group G] in
theorem measurable_atom (g : G) : Measurable (atom c g) := by
  unfold atom survival
  fun_prop

omit [Group G] in
theorem measurable_step [Countable G] (g : G) {f : G → ℝ → ℝ≥0∞}
    (hf : ∀ h, Measurable (f h)) : Measurable (step c g f) := by
  unfold step
  simp_rw [← lintegral_indicator measurableSet_Ioc]
  apply Measurable.lintegral_prod_right
  change Measurable (Set.indicator {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}
    (fun p => atom c g (p.1 - p.2) * ∑' h, ENNReal.ofReal (row c g h) * f h p.2))
  exact (((measurable_atom c g).comp (measurable_fst.sub measurable_snd)).mul
    (Measurable.tsum fun h => measurable_const.mul ((hf h).comp measurable_snd))).indicator
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst))

omit [Group G] in
theorem complete (g : G) (t : ℝ) (ht : 0 ≤ t) :
    step c g (fun _ _ => 1) t + atom c g t = 1 := by
  have hm := mass c g
  simp only [step, mul_one, ← ENNReal.ofReal_tsum_of_nonneg (row_nonneg c g) hm.summable,
    hm.tsum_eq]
  have ha : Measurable (fun s => atom c g (t - s)) :=
    (measurable_atom c g).comp (measurable_const.sub measurable_id)
  rw [lintegral_mul_const _ ha]
  have hi : IntegrableOn (fun s => survival (‖vec c g‖ ^ 2) (t - s)) (Ioc 0 t) :=
    (show Continuous (fun s => survival (‖vec c g‖ ^ 2) (t - s)) by
      unfold survival; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ survival (‖vec c g‖ ^ 2) t := (Real.exp_pos _).le
  have hu : survival (‖vec c g‖ ^ 2) t ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))
  unfold atom
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), mul_comm,
    ← ENNReal.ofReal_mul (sq_nonneg _), HoldingLaw.integral _ _ ht,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hu) hn, sub_add_cancel, ENNReal.ofReal_one]

omit [Group G] in
theorem bound [Countable G] (g : G) (t : ℝ) (ht : 0 ≤ t)
    (n : ℕ) (f : ℕ → G → ℝ → ℝ≥0∞) (hf : ∀ i h, Measurable (f i h))
    (hb : ∀ h s, 0 ≤ s → ∑ i ∈ Finset.range n, f i h s ≤ 1) :
    (∑ i ∈ Finset.range n, step c g (f i) t) + atom c g t ≤ 1 := by
  have hm (i : ℕ) : Measurable (fun s => atom c g (t - s) *
      ∑' h, ENNReal.ofReal (row c g h) * f i h s) :=
    ((measurable_atom c g).comp (measurable_const.sub measurable_id)).mul
      (Measurable.tsum fun h => measurable_const.mul (hf i h))
  apply le_trans _ (complete c g t ht).le
  apply add_le_add_left
  unfold step
  rw [← lintegral_finsetSum _ (fun i _ => hm i)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp only [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  exact mul_le_mul_right (ENNReal.tsum_le_tsum fun h =>
    mul_le_mul_right (hb h s hs.1.le) _) _

end
end Microstates.FirstSplit
