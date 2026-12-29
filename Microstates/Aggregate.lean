import Microstates.Splitting
import Microstates.Recovery
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Integral estimates for recovery in Lemma 3.4

The loss in a split is at most the sum of the losses of the two factors.
Each weighted series is measurable because its weights have countable support,
and is bounded by twice the row mass. These bounds justify the finite sum of
integrals and the comparison with the primitive of the total loss.
-/

namespace Microstates.Aggregate

open MeasureTheory Set

variable {G : Type*} [Group G]

/-- The equation for the squared residual before the inequality in (3.5).
The row mass of w is the squared norm of the cocycle. -/
def Equation (w : G → G → ℝ) (q : ℝ → G → ℝ) (g : G) : Prop :=
  ∀ t : ℝ, 0 ≤ t → q t g = ∫ s in (0 : ℝ)..t,
    Real.exp (-(t - s) * ∑' h, w g h) *
      ∑' h, w g h * (1 - (1 - q s h) * (1 - q s (h⁻¹ * g)))

noncomputable def split (w : G → G → ℝ) (q : ℝ → G → ℝ) (g : G) (s : ℝ) : ℝ :=
  ∑' h, w g h * (q s h + q s (h⁻¹ * g))

omit [Group G] in
private theorem measurable_series {a : G → ℝ} (ha : Summable a)
    {f : G → ℝ → ℝ} (hf : ∀ h, Measurable (f h)) :
    Measurable (fun s => ∑' h, a h * f h s) := by
  let S := Function.support a
  haveI : Countable S := ha.countable_support.to_subtype
  have he (s : ℝ) : (∑' h : S, a h.val * f h.val s) = ∑' h, a h * f h s := by
    refine tsum_subtype_eq_of_support_subset (s := S) (f := fun h => a h * f h s) ?_
    intro h hh
    exact fun hz => hh (by simp [show a h = 0 from hz])
  simp_rw [← he]
  exact Measurable.tsum fun h => measurable_const.mul (hf h.val)

omit [Group G] in
private theorem series_bound {a f : G → ℝ} (ha : Summable a) (hp : ∀ h, 0 ≤ a h)
    (hf : ∀ h, f h ∈ Icc (0 : ℝ) 2) :
    Summable (fun h => a h * f h) ∧
      (∑' h, a h * f h) ∈ Icc (0 : ℝ) ((∑' h, a h) * 2) := by
  have hn (h : G) : 0 ≤ a h * f h := mul_nonneg (hp h) (hf h).1
  have hu (h : G) : a h * f h ≤ a h * 2 :=
    mul_le_mul_of_nonneg_left (hf h).2 (hp h)
  have hs := Summable.of_nonneg_of_le hn hu (ha.mul_right 2)
  refine ⟨hs, tsum_nonneg hn, ?_⟩
  rw [← tsum_mul_right]
  exact hs.tsum_le_tsum hu (ha.mul_right 2)

private theorem integrable_bound {t C : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∀ s ∈ Icc (0 : ℝ) t, f s ∈ Icc (0 : ℝ) C) :
    IntervalIntegrable f volume 0 t := by
  apply (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable
  rw [uIoc_of_le ht]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  obtain ⟨hl, hu⟩ := h s ⟨hs.1.le, hs.2⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg hl] using hu

private theorem elementary {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    1 - (1 - x) * (1 - y) ∈ Icc (0 : ℝ) 2 ∧
    x + y ∈ Icc (0 : ℝ) 2 ∧ 1 - (1 - x) * (1 - y) ≤ x + y := by
  have ha := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)
  have hb := mul_le_of_le_one_right (sub_nonneg.mpr hx.2) (sub_le_self 1 hy.1)
  have hc := mul_nonneg hx.1 hy.1
  rcases hx with ⟨hx, hx'⟩
  rcases hy with ⟨hy, hy'⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩

variable {w : G → G → ℝ} {q : ℝ → G → ℝ} {g : G} {t : ℝ}

/-- The integral split comparison and integrability of its right-hand side. -/
theorem split_bound (hw : Summable (w g)) (hp : ∀ h, 0 ≤ w g h)
    (hm : ∀ h, Measurable (fun s => q s h))
    (hq : ∀ s ≥ 0, ∀ h, q s h ∈ Icc (0 : ℝ) 1)
    (he : Equation w q g) (ht : 0 ≤ t) :
    IntervalIntegrable (split w q g) volume 0 t ∧
      q t g ≤ ∫ s in (0 : ℝ)..t, split w q g s := by
  let f (h : G) (s : ℝ) := 1 - (1 - q s h) * (1 - q s (h⁻¹ * g))
  let r := ∑' h, w g h
  let d (s : ℝ) := Real.exp (-(t - s) * r)
  have hb (s : ℝ) (hs : 0 ≤ s) (h : G) := elementary (hq s hs h) (hq s hs (h⁻¹ * g))
  have hn (s : ℝ) (hs : 0 ≤ s) := series_bound hw hp (f := fun h => f h s)
    (fun h => (hb s hs h).1)
  have hu (s : ℝ) (hs : 0 ≤ s) := series_bound hw hp
    (f := fun h => q s h + q s (h⁻¹ * g)) (fun h => (hb s hs h).2.1)
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : d s ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr hs.2)) (tsum_nonneg hp))
  have hi : IntervalIntegrable (split w q g) volume 0 t :=
    integrable_bound ht (measurable_series hw (fun h => (hm h).add (hm (h⁻¹ * g))))
      (fun s hs => (hu s hs.1).2)
  have hmf : Measurable (fun s => ∑' h, w g h * f h s) :=
    measurable_series hw fun h => measurable_const.sub
      ((measurable_const.sub (hm h)).mul (measurable_const.sub (hm (h⁻¹ * g))))
  have hit : IntervalIntegrable (fun s => d s * ∑' h, w g h * f h s) volume 0 t := by
    have hmd : Measurable d := by unfold d; fun_prop
    refine integrable_bound (C := r * 2) ht (hmd.mul hmf) ?_
    intro s hs
    exact ⟨mul_nonneg (Real.exp_pos _).le (hn s hs.1).2.1,
      (mul_le_of_le_one_left (hn s hs.1).2.1 (hd s hs)).trans (hn s hs.1).2.2⟩
  refine ⟨hi, ?_⟩
  rw [he t ht]
  apply intervalIntegral.integral_mono_on ht hit hi
  intro s hs
  refine (mul_le_of_le_one_left (hn s hs.1).2.1 (hd s hs)).trans ?_
  exact (hn s hs.1).1.tsum_le_tsum
    (fun h => mul_le_mul_of_nonneg_left (hb s hs.1 h).2.2 (hp h)) (hu s hs.1).1

private theorem measurable_gronwall {D : ℝ → ℝ} {K C : ℝ} (hK : 0 ≤ K)
    (hm : Measurable D) (hd : ∀ s ≥ 0, D s ∈ Icc (0 : ℝ) C)
    (hb : ∀ t ≥ 0, D t ≤ 2 * K * ∫ s in (0 : ℝ)..t, D s)
    (ht : 0 ≤ t) : D t = 0 := by
  let d (s : ℝ) := D (max s 0)
  let P (t : ℝ) := ∫ s in (0 : ℝ)..t, d s
  have hi (a b : ℝ) : IntervalIntegrable d volume a b := by
    have hmd : Measurable d := hm.comp (measurable_id.max measurable_const)
    apply (intervalIntegrable_const (c := C)).mono_fun' hmd.aestronglyMeasurable
    filter_upwards with s
    have hs := hd (max s 0) (le_max_right _ _)
    change ‖D (max s 0)‖ ≤ C
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hc : Continuous P := intervalIntegral.continuous_primitive hi 0
  have hp (u : ℝ) (hu : 0 ≤ u) : 0 ≤ P u :=
    intervalIntegral.integral_nonneg hu fun s _ => (hd (max s 0) (le_max_right _ _)).1
  have hbound (u : ℝ) (hu : 0 ≤ u) : D u ≤ 2 * K * P u := by
    have he : (∫ s in (0 : ℝ)..u, D s) = P u := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hu]
      exact fun s hs => congrArg D (max_eq_left hs.1).symm
    exact (hb u hu).trans_eq (congrArg (2 * K * ·) he)
  have hz : P t = 0 := by
    apply Recovery.integral_gronwall hK P hc.continuousOn hp _ t ht
    intro u hu
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hu (hi 0 u) ((hc.intervalIntegrable 0 u).const_mul _)
    intro s hs
    simpa only [d, max_eq_left hs.1] using hbound s hs.1
  exact le_antisymm (by simpa [hz] using hbound t ht) (hd t ht).1

variable {F : Finset G} {K : ℝ}
    (hF : ∀ g ∈ F, g⁻¹ ∈ F)
    (hw : ∀ g ∈ F, Summable (w g)) (hp : ∀ g ∈ F, ∀ h, 0 ≤ w g h)
    (hiw : ∀ g h, w g⁻¹ (g⁻¹ * h) = w g h)
    (hm : ∀ h, Measurable (fun s => q s h))
    (hq : ∀ s ≥ 0, ∀ h, q s h ∈ Icc (0 : ℝ) 1)
    (hsym : ∀ s ≥ 0, ∀ h, q s h⁻¹ = q s h)
    (hj : ∀ s ≥ 0, (∑' h, (∑ g ∈ F, w g h) * q s h) ≤ K * ∑ g ∈ F, q s g)
    (he : ∀ g ∈ F, Equation w q g)

include hF hw hp hiw hm hq hsym hj he

/-- Summing (3.5), using the inversion identity and applying the scalar Jones bound. -/
theorem integrated_bound (ht : 0 ≤ t) :
    ∑ g ∈ F, q t g ≤ 2 * K * ∫ s in (0 : ℝ)..t, ∑ g ∈ F, q s g := by
  have hb (g : G) (hg : g ∈ F) := split_bound (hw g hg) (hp g hg) hm hq (he g hg) ht
  have hi (g : G) (hg : g ∈ F) := (hb g hg).1
  have hs : IntervalIntegrable (fun s => ∑ g ∈ F, split w q g s) volume 0 t := by
    convert IntervalIntegrable.sum F hi using 1
    funext s
    rw [Finset.sum_apply]
  have hd : IntervalIntegrable (fun s => ∑ g ∈ F, q s g) volume 0 t := by
    have h (g : G) (_ : g ∈ F) : IntervalIntegrable (fun s => q s g) volume 0 t :=
      integrable_bound ht (hm g) (fun s h' => hq s h'.1 g)
    convert IntervalIntegrable.sum F h using 1
    funext s
    rw [Finset.sum_apply]
  refine (Finset.sum_le_sum (fun g hg => (hb g hg).2)).trans ?_
  rw [← intervalIntegral.integral_finsetSum hi, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ht hs (hd.const_mul _)
  intro s hst
  have hsum (g : G) (hg : g ∈ F) : Summable (fun h => w g h * q s h) :=
    .of_nonneg_of_le (fun h => mul_nonneg (hp g hg h) (hq s hst.1 h).1)
      (fun h => mul_le_of_le_one_right (hp g hg h) (hq s hst.1 h).2) (hw g hg)
  unfold split
  rw [Splitting.split_sum F hF w hiw (q s) (hsym s hst.1) hsum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hj s hst.1) (by norm_num)

/-- The weighted integral equation forces the loss to vanish on the generators.
Time dependence need only be measurable, since the primitive is continuous. -/
theorem recover (hK : 0 ≤ K) (ht : 0 ≤ t) (hg : g ∈ F) : q t g = 0 := by
  let D (s : ℝ) := ∑ i ∈ F, q s i
  have md : Measurable D := Finset.measurable_sum F fun i _ => hm i
  have bd (s : ℝ) (hs : 0 ≤ s) : D s ∈ Icc (0 : ℝ) F.card := by
    refine ⟨Finset.sum_nonneg (fun i _ => (hq s hs i).1), ?_⟩
    simpa using Finset.sum_le_card_nsmul F (q s) 1 (fun i _ => (hq s hs i).2)
  have hz : D t = 0 := measurable_gronwall hK md bd
    (fun _ hx => integrated_bound hF hw hp hiw hm hq hsym hj he hx) ht
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hq t ht i).1)).mp hz g hg

end Microstates.Aggregate
