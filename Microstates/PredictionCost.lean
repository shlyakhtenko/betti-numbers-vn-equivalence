import Microstates.ChannelAdvance

namespace Microstates.PredictionCost
open MeasureTheory Filter Topology Real MatrixTuple MicrostateProfile
open Prediction ChannelAdvance ChannelProfile
noncomputable section
variable {A : Type*} [NormedRing A] [Algebra ℂ A] {n : ℕ}
    (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) {r : ℝ → ℝ}

def costs (u : ℝ) := {c : ℝ | 0 ≤ c ∧ Valid τ X (exp u) c}
def value (u : ℝ) := sInf (costs τ X u)

theorem base : (radius X)^2 / 2 ∈ costs τ X 0 := by
  exact ⟨by positivity, by rw [exp_zero]; exact start τ X⟩

theorem lower (u : ℝ) : BddBelow (costs τ X u) := ⟨0,fun _ h => h.1⟩

variable (predict : ∀ u : ℝ, 0 ≤ u → ∀ R : ℝ, r u < R → Possible τ X (exp u) R)

include predict in
theorem extend {s t c R : ℝ} (hs : 0 ≤ s) (ht : s ≤ t)
    (hc : c ∈ costs τ X s) (hr : r s < R) :
    c + (exp (t-s)-1)*R/2 ∈ costs τ X t := by
  have h := predict s hs R hr
  have hR : 0 ≤ R := by obtain ⟨_,h₀,h₁,_⟩ := h; exact h₀.trans h₁.le
  have h₁ := exp_le_exp.mpr ht
  have h₂ := sub_nonneg.mpr (one_le_exp_iff.mpr (sub_nonneg.mpr ht))
  refine ⟨add_nonneg hc.1 (by positivity),?_⟩
  have ha := advance τ X (exp_pos s) (sub_nonneg.mpr h₁) hc.2 h
  rwa [add_sub_cancel,sub_div,div_self (exp_pos s).ne',← exp_sub] at ha

include predict in
theorem exists_cost {t : ℝ} (ht : 0 ≤ t) : (costs τ X t).Nonempty :=
  ⟨_,extend τ X predict le_rfl ht (base τ X) (lt_add_one (r 0))⟩

include predict in
theorem increment (s t : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) :
    value τ X t - value τ X s ≤ (exp (t-s)-1)*(r s/2) := by
  rw [sub_le_comm]
  apply le_csInf (exists_cost τ X predict hs)
  intro c hc
  rw [sub_le_comm]
  have hi : Tendsto (fun R => (exp (t-s)-1)*(R/2)) (𝓝[>] (r s)) (𝓝 ((exp (t-s)-1)*(r s/2))) :=
    (by fun_prop : Continuous (fun R : ℝ => (exp (t-s)-1)*(R/2))).continuousWithinAt
  apply ge_of_tendsto hi
  filter_upwards [self_mem_nhdsWithin] with R hR
  have h := csInf_le (lower τ X t) (extend τ X predict hs ht hc (show r s < R from hR))
  unfold value
  linarith

end
end Microstates.PredictionCost
