import Microstates.ChannelProfile
import Microstates.ChannelLoss

namespace Microstates.Prediction
open MeasureTheory Filter Topology Real MatrixTuple GUE PackingReduction HighProbability
open MicrostateProfile UniformLift JointProbability ChannelRisk
open scoped GaussianPacking
noncomputable section
variable {A : Type*} [NormedRing A] [Algebra ℂ A] {n : ℕ}
    (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) {p r R : ℝ}

abbrev Predictor (n : ℕ) := ∀ N, Space n N → Space n N

def Achieves (p r : ℝ) (P : Predictor n) :=
  (∀ N, Measurable (P N)) ∧
    ∀ (M : ℕ → ℕ), Tendsto M atTop atTop → ∀ (x : ∀ k, Space n (M k)),
      converges τ X (Jung.cutoff X) M x →
      holds (fun k => law (M k)) (fun k ω =>
        loss p (P (M k)) (x k) (first sampleMatrix n (M k) ω) ≤ r)

def Possible (p R : ℝ) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ r < R ∧ ∃ P, Achieves τ X p r P

theorem uniform {P : Predictor n} (h : Achieves τ X p r P) {δ : ℝ} (hd : 0 < δ) :
    ∃ t : Tolerance, ∀ᶠ N in atTop, ∀ x ∈ microstates τ X (Jung.cutoff X) t N,
      (SmallBall.scaledGaussian (Space n N) N).real {z | ¬ loss p (P N) x z ≤ r} < δ := by
  by_contra hbad
  have bad (k : ℕ) : ∃ N ≥ k, ∃ x ∈ microstates τ X (Jung.cutoff X) (accuracy k) N,
      ¬ (SmallBall.scaledGaussian (Space n N) N).real {z | ¬ loss p (P N) x z ≤ r} < δ := by
    by_contra! h'
    apply hbad
    refine ⟨accuracy k,?_⟩
    filter_upwards [eventually_ge_atTop k] with N hN
    simpa only [not_le] using h' N hN
  choose M hM using bad
  choose x hx using fun k => (hM k).2
  have ht : Tendsto M atTop atTop := tendsto_atTop_mono (fun k => (hM k).1) tendsto_id
  have hi : converges τ X (Jung.cutoff X) M x := by
    intro i
    filter_upwards [eventually_fine i] with k hk
    exact MicrostateProfile.mono τ X _ (j := accuracy k) hk.1 hk.2 (hx k).1
  have hu := h.2 M ht x hi
  unfold holds at hu
  obtain ⟨k,hk⟩ := (hu.eventually (gt_mem_nhds hd)).exists
  have hm := h.1 (M k)
  have hs : MeasurableSet {z | ¬ loss p (P (M k)) (x k) z ≤ r} :=
    (measurableSet_le (show Measurable (loss p (P (M k)) (x k)) by unfold loss; fun_prop)
      measurable_const).compl
  apply (hx k).2
  rw [← (law_first n (M k)).measureReal_eq (p := fun z => ¬ loss p (P (M k)) (x k) z ≤ r) hs]
  exact hk

end
end Microstates.Prediction
