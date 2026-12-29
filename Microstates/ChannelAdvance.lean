import Microstates.Prediction

namespace Microstates.ChannelAdvance
open MeasureTheory Filter Topology Real MatrixTuple MicrostateProfile UniformLift
open ChannelProfile ChannelRisk Prediction
open scoped GaussianPacking
noncomputable section
variable {A : Type*} [NormedRing A] [Algebra ℂ A] {n : ℕ}
    (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) {p d R C : ℝ}

def radius := √n * Jung.cutoff X

theorem size {N : ℕ} {t : Tolerance} {x : Space n N}
    (hx : x ∈ microstates τ X (Jung.cutoff X) t N) : ‖x‖ ≤ radius X := by
  have h := cutoff_ball τ X (le_trans (by norm_num) (Jung.cutoff_ge X)) t N hx
  rwa [Metric.mem_closedBall,dist_zero_right] at h

theorem start : Valid τ X 1 ((radius X)^2 / 2) := by
  refine ⟨accuracy 0,?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN s hs h
  exact initial hN hs (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (size τ X (h hx)) 2)

theorem advance (hp : 0 < p) (hd : 0 ≤ d) (h : Valid τ X p C) (hR : Possible τ X p R) :
    Valid τ X (p+d) (C + d/p*R/2) := by
  obtain ⟨r,hr,hrR,P,hP⟩ := hR
  let K := √p * radius X + √r
  have hk : 0 < (2*K)^2 + 1 := by positivity
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := Prediction.uniform τ X hP (δ := (R-r)/((2*K)^2+1))
    (div_pos (sub_pos.mpr hrR) hk)
  obtain ⟨k,⟨h₁,h₂⟩,h₃,h₄⟩ := ((eventually_fine t).and (eventually_fine u)).exists
  refine ⟨accuracy k,?_⟩
  filter_upwards [ht,hu,eventually_gt_atTop 0] with N hn hn' hN s hs hw
  have h₅ := hn s hs (hw.trans (MicrostateProfile.mono τ X _ h₁ h₂))
  refine ChannelRisk.step hN hp hd h₅ (ChannelClip.measurable (hP.1 N) p K) ?_
  intro x hx
  have h₆ := hn' x (MicrostateProfile.mono τ X _ h₃ h₄ (hw hx))
  have h₇ : ‖√p • x‖ + √r ≤ K := by
    rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (size τ X (hw hx)) (sqrt_nonneg _)) _
  obtain ⟨hi,he⟩ := ChannelLoss.expectation (μ := SmallBall.scaledGaussian (Space n N) N)
    hp (hP.1 N) hr h₇
  refine ⟨hi,he.trans ?_⟩
  have h₈ := (lt_div_iff₀ hk).mp h₆
  linarith only [h₈,show 0 ≤ (SmallBall.scaledGaussian (Space n N) N).real
    {z | ¬ loss p (P N) x z ≤ r} from measureReal_nonneg]

end
end Microstates.ChannelAdvance
