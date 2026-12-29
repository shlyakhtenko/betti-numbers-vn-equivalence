import Microstates.PredictionCost
import Microstates.RiskIntegral

namespace Microstates.IntegratedRisk
open Filter Topology Real MeasureTheory MicrostateProfile Set EntropyFromFisher
open Prediction PredictionCost ChannelAdvance
noncomputable section
variable {A : Type*} [NormedRing A] [Algebra ℂ A] {n : ℕ}
    (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) {J : ℝ → ℝ}
    (hj : ∀ u, 0 ≤ J u) (hb : ∀ u, J u ≤ n) (hi : ∀ T, IntegrableOn J (Ioc 0 T))
    (predict : ∀ u : ℝ, 0 ≤ u → ∀ R : ℝ, n - J u < R → Possible τ X (exp u) R)

include hj hb hi predict in
theorem total {T : ℝ} (ht : 0 < T) :
    value τ X T + (∫ x in Ioc 0 T, J x)/2 ≤ (n:ℝ)*T/2 + (radius X)^2/2 := by
  have hJ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (hi T)
  have h₁ : IntervalIntegrable (fun x => ((n:ℝ)-J x)/2) volume 0 T :=
    (intervalIntegral.intervalIntegrable_const.sub hJ).div_const 2
  have h := RiskIntegral.total (V := value τ X) (K := (n:ℝ)/2)
    (r := fun x => ((n:ℝ)-J x)/2) (by positivity) (fun x => by linarith [hj x])
    (increment τ X predict) (fun x => by linarith [hb x]) h₁ ht
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    intervalIntegral.intervalIntegrable_const hJ,intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_of_le ht.le] at h
  have h₀ : value τ X 0 ≤ (radius X)^2/2 := csInf_le (lower τ X 0) (base τ X)
  linarith

theorem terminal {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (h : √n * 16 < exp b) :
    √n * 16 < √(exp (2 * |log a| + 2*b)) * a := by
  rw [abs_of_neg (log_neg ha ha'),← mul_add,two_mul,exp_add,← sq,sqrt_sq (exp_pos _).le,
    exp_add,exp_neg,exp_log ha]
  rwa [mul_comm _ (exp b),mul_assoc,inv_mul_cancel₀ ha.ne',mul_one]

include hj hb hi predict in
theorem comparison (hne : Approximable τ X (Jung.cutoff X)) :
    ∃ C, Comparison τ X J C := by
  let b := √n * 16 + 1
  have hb₀ : 0 < b := by unfold b; positivity
  have he : √n * 16 < exp b := by
    have h := add_one_le_exp b
    unfold b at *
    linarith
  refine ⟨(radius X)^2/2 + (exp (2*b)-1)*((n:ℝ)/2),?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one' ℝ))]
    with a ha ha'
  change 0 < a at ha
  change a < 1 at ha'
  let T := 2 * |log a|
  have ht : 0 < T := mul_pos zero_lt_two (abs_pos.mpr (log_neg ha ha').ne)
  have h₁ : Jung.packing τ X a ≤ value τ X (T+2*b) := by
    apply le_csInf (exists_cost τ X predict (by positivity))
    exact fun c hc => ChannelProfile.upper τ X hne ha (exp_pos _) (terminal ha ha' he) hc.2
  have h₂ := increment τ X predict T (T+2*b) ht.le (by linarith)
  rw [add_sub_cancel_left] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (show ((n:ℝ)-J T)/2 ≤ n/2 by linarith [hj T])
    (sub_nonneg.mpr (one_le_exp_iff.mpr (show 0 ≤ 2*b by positivity)))
  have h₄ := total τ X hj hb hi predict ht
  change Jung.packing τ X a + (∫ u in Ioc 0 T, J u) / 2 ≤ _
  linarith only [h₁,h₂,h₃,h₄,show (n:ℝ)*T/2 = n*|log a| by unfold T; ring]

end
end Microstates.IntegratedRisk
