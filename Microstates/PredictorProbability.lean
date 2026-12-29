import Microstates.PredictorLimit

namespace Microstates.PredictorProbability
open Filter Topology MatrixTuple MicrostateProfile UniformLift PredictorTuple
open Prediction ChannelRisk TracialAction JacobianScore GUE PackingReduction
open scoped ComplexOrder GaussianPacking
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) {n : ℕ} (X : Fin n → A) (S : ℕ → A) (u : ℝ)

theorem achieves (hτ : φ 1 = 1) (hs : ∀ i, IsSelfAdjoint (S i)) {Y : Fin n → A}
    (hy : ∀ i, IsSelfAdjoint (Y i)) {P : Predictor n} (hm : ∀ N, Measurable (P N))
    (hP : Represents (noisy X (fun j => S j) u) Y P)
    (hf : JointProbability.mixed φ.toLinearMap X S (Jung.cutoff X))
    {r : ℝ} (hr : ∑ i, ‖embed φ (S i.val - Y i)‖^2 < r) :
    Achieves φ.toLinearMap X (Real.exp u) r P := by
  have h : ∃ k : ℕ, ∀ N ≥ k, ∀ (x : Space n N) (s : ℕ → selfAdjoint (Mat N)),
      Joint φ.toLinearMap X S (Jung.cutoff X) (accuracy k) k x s →
      loss (Real.exp u) (P N) x (fun i => s i.val) ≤ r := by
    by_contra! h
    choose M hM x s hi he using h
    have ht : Tendsto M atTop atTop := tendsto_atTop_mono hM tendsto_id
    have hl := PredictorLimit.limit φ X S u hτ hs hy hP ht (improves_of_diagonal hi)
    obtain ⟨k,hk⟩ := (hl.eventually (gt_mem_nhds hr)).exists
    exact (he k).not_ge (le_of_lt hk)
  obtain ⟨k,hk⟩ := h
  refine ⟨hm,?_⟩
  intro M ht x hx
  apply HighProbability.mono (JointProbability.sequence (GUENorm.cutoff (Jung.cutoff_ge X))
    hf ht hx k (accuracy k))
  filter_upwards [ht.eventually (eventually_ge_atTop k)] with i hi ω hω
  exact hk (M i) hi (x i) (sampleMatrix (M i) ω) hω

theorem possible (hτ : φ 1 = 1) (ht : ∀ a b, φ (a*b) = φ (b*a))
    (hx : ∀ i, IsSelfAdjoint (X i)) (hs : ∀ i, IsSelfAdjoint (S i))
    (hv : ∀ i, φ (S i * S i) = 1)
    (hf : JointProbability.mixed φ.toLinearMap X S (Jung.cutoff X))
    {R : ℝ} (hr : n - score φ X (fun j => S j) u < R) :
    Possible φ.toLinearMap X (Real.exp u) R := by
  obtain ⟨Y,hY,hy,he⟩ := PredictionDistance.choose φ ht X (fun j => S j)
    (fun j => hs j) (fun j => hv j) u hr
  obtain ⟨r,h₁,h₂⟩ := exists_between he
  obtain ⟨P,hm,hP⟩ := realize _ Y (PredictorLimit.symmetric X S u hx hs) hy hY
  exact ⟨r,(Finset.sum_nonneg (fun i _ => sq_nonneg _)).trans h₁.le,h₂,P,
    achieves φ X S u hτ hs hy hm hP hf h₁⟩

end
end Microstates.PredictorProbability
