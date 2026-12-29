import Microstates.ProjectedLimit

/-!
# Continuity of the loss in Lemma 3.4

The later expectation agrees with the earlier expectation on the earlier
past. Thus the residuals at any two times can be compared using a single
orthogonal projection. The scalar correlation of the unitaries suffices
for continuity in trace mean square.
-/

namespace Microstates.LossContinuity

open Filter Set TraceDistance TraceProjection
open scoped Topology
noncomputable section

variable {A : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ} {V : ℝ → A}
  {W B : ℝ → StarSubalgebra ℂ A} {E : ℝ → A → A} {r s t : ℝ}

def TraceContinuous (τ : A →ₗ[ℂ] ℂ) (V : ℝ → A) : Prop :=
  ∀ s ≥ 0, Tendsto (fun t ↦ square τ (V t - V s)) (𝓝[Ici 0] s) (𝓝 0)

/-- Orthogonal residuals are contractive in the trace L² norm. This uses only
the expectation identities, with no linearity assumption on the function. -/
theorem contractive (ht : FaithfulTrace τ) {D : StarSubalgebra ℂ A} {P : A → A}
    (hP : IsExpectation τ D P) (x y : A) :
    square τ (x - P x - (y - P y)) ≤ square τ (x - y) := by
  let d := P x - P y
  let z := x - P x - (y - P y)
  have hd : d ∈ D := sub_mem (hP.mem _) (hP.mem _)
  have hl : τ (star z * d) = 0 := by
    unfold z
    rw [star_sub, sub_mul, map_sub, orthogonal_left hP _ hd, orthogonal_left hP _ hd, sub_self]
  have hr : τ (star d * z) = 0 := by
    unfold z
    rw [mul_sub, map_sub, orthogonal_right hP _ hd, orthogonal_right hP _ hd, sub_self]
  have hz : square τ (z + d) = square τ z + square τ d := by
    rw [square, star_add, add_mul, mul_add, mul_add, map_add, map_add, map_add, hl, hr,
      add_zero, zero_add, Complex.add_re]
    rfl
  rw [show x - y = z + d by unfold z d; abel, hz]
  exact le_add_of_nonneg_right (ht.nonneg _)

theorem residual_bound (ht : FaithfulTrace τ) (hE : ∀ t ≥ 0, IsExpectation τ (B t) (E t))
    (had : ∀ s ≥ 0, V s ∈ W s)
    (hpast : ∀ s t, 0 ≤ s → s ≤ t → ∀ x ∈ W s, E t x = E s x)
    (hs : 0 ≤ s) (ht0 : 0 ≤ t) :
    square τ (V t - E t (V t) - (V s - E s (V s))) ≤ square τ (V t - V s) := by
  rcases le_total s t with h | h
  · rw [← hpast s t hs h (V s) (had _ hs)]
    exact contractive ht (hE _ ht0) _ _
  · rw [← hpast t s ht0 h (V t) (had _ ht0)]
    exact contractive ht (hE _ hs) _ _

theorem residual_continuous (ht : FaithfulTrace τ) (hE : ∀ t ≥ 0, IsExpectation τ (B t) (E t))
    (had : ∀ s ≥ 0, V s ∈ W s)
    (hpast : ∀ s t, 0 ≤ s → s ≤ t → ∀ x ∈ W s, E t x = E s x)
    (hc : TraceContinuous τ V) :
    TraceContinuous τ (fun s ↦ V s - E s (V s)) := by
  intro s hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hc s hs)
    (Eventually.of_forall fun _ ↦ ht.nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht0
  exact residual_bound ht hE had hpast hs ht0

theorem square_continuous (ht : FaithfulTrace τ) (hc : TraceContinuous τ V) :
    ContinuousOn (fun s ↦ square τ (V s)) (Ici 0) := by
  intro s hs
  refine Filter.tendsto_iff_seq_tendsto.mpr fun u hu ↦ ?_
  exact ProjectedLimit.square_tendsto ht (R := fun m ↦ V (u m)) ((hc s hs).comp hu)

theorem continuousOn (ht : FaithfulTrace τ) (hE : ∀ t ≥ 0, IsExpectation τ (B t) (E t))
    (had : ∀ s ≥ 0, V s ∈ W s)
    (hpast : ∀ s t, 0 ≤ s → s ≤ t → ∀ x ∈ W s, E t x = E s x)
    (hc : TraceContinuous τ V) :
    ContinuousOn (fun s ↦ distanceSq τ (B s) (V s)) (Ici 0) :=
  (square_continuous ht (residual_continuous ht hE had hpast hc)).congr
    fun s hs ↦ distanceSq_eq (hE s hs) ht.nonneg _

private theorem cross_symm (ht : FaithfulTrace τ) (x y : A) :
    (τ (star x * y)).re = (τ (star y * x)).re := by
  rw [← Complex.conj_re (τ (star x * y)), ← Complex.star_def, ← ht.star_eq,
    star_mul, star_star]

/-- For unitaries the second moment of a difference uses only the real
part of the correlation. -/
theorem square_sub_unitary (ht : FaithfulTrace τ) {x y : A} (hx : x ∈ unitary A)
    (hy : y ∈ unitary A) : square τ (x - y) = 2 * (1 - (τ (star x * y)).re) := by
  rw [square, star_sub, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub,
    (Unitary.mem_iff.mp hx).1, (Unitary.mem_iff.mp hy).1, ht.one,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.one_re, cross_symm ht y x]
  ring

theorem of_correlation (ht : FaithfulTrace τ) (hu : ∀ t ≥ 0, V t ∈ unitary A)
    (hcor : ∀ s t, 0 ≤ s → s ≤ t →
      (τ (star (V s) * V t)).re = Real.exp (-(t - s) * r / 2)) :
    TraceContinuous τ V := by
  intro s hs
  let f (t : ℝ) := 2 * (1 - Real.exp (-|t - s| * r / 2))
  have h : Continuous f := by unfold f; fun_prop
  have hl := h.continuousWithinAt (x := s) (s := Ici 0) |>.tendsto
  rw [show f s = 0 by simp [f]] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht0
  rw [square_sub_unitary ht (hu t ht0) (hu s hs)]
  unfold f
  rcases le_total s t with hst | hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hst), cross_symm ht, hcor s t hs hst]
  · rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub t s, hcor t s ht0 hst]

theorem of_abs_correlation (ht : FaithfulTrace τ) (hu : ∀ t ≥ 0, V t ∈ unitary A)
    (hcor : ∀ s ≥ 0, ∀ t ≥ 0,
      (τ (star (V s) * V t)).re = Real.exp (-|t - s| * r / 2)) :
    TraceContinuous τ V := by
  refine of_correlation (r := r) ht hu fun s t hs hst ↦ ?_
  rw [hcor _ hs _ (hs.trans hst), abs_of_nonneg (sub_nonneg.mpr hst)]

theorem continuousOn_of_correlation (ht : FaithfulTrace τ)
    (hE : ∀ t ≥ 0, IsExpectation τ (B t) (E t)) (had : ∀ s ≥ 0, V s ∈ W s)
    (hpast : ∀ s t, 0 ≤ s → s ≤ t → ∀ x ∈ W s, E t x = E s x)
    (hu : ∀ t ≥ 0, V t ∈ unitary A)
    (hcor : ∀ s t, 0 ≤ s → s ≤ t →
      (τ (star (V s) * V t)).re = Real.exp (-(t - s) * r / 2)) :
    ContinuousOn (fun s ↦ distanceSq τ (B s) (V s)) (Ici 0) :=
  continuousOn ht hE had hpast (of_correlation ht hu hcor)

end
end Microstates.LossContinuity
