import Microstates.ChannelSuccess
import Microstates.ChannelRisk
import Microstates.Jung

namespace Microstates.ChannelProfile
open Filter Topology Real MatrixTuple MicrostateProfile Clouds AsymptoticPacking
open GaussianChain ChannelSuccess MeasureTheory
open scoped GaussianPacking
noncomputable section
variable {A : Type*} [NormedRing A] [Algebra ℂ A] {n : ℕ}
    (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) {a p C : ℝ}

def Valid (p C : ℝ) : Prop :=
  ∃ t : Tolerance, ∀ᶠ N in atTop, ∀ s : Finset (Space n N), s.Nonempty →
    (s : Set _) ⊆ microstates τ X (Jung.cutoff X) t N → Bound N p s C

theorem upper (hne : Approximable τ X (Jung.cutoff X)) (ha : 0 < a)
    (hp : 0 < p) (hr : √n * 16 < √p * a) (h : Valid τ X p C) :
    Jung.packing τ X a ≤ C := by
  obtain ⟨t,ht⟩ := h
  have hR : 0 ≤ Jung.cutoff X := le_trans (by norm_num) (Jung.cutoff_ge X)
  have htb (N) : TotallyBounded (microstates τ X (Jung.cutoff X) t N) :=
    (isCompact_closedBall _ _).totallyBounded.subset (cutoff_ball τ X hR t N)
  rw [Jung.packing_eq τ X hne ha]
  refine (AsymptoticPacking.profile_le _ (bounded τ X hR ha) t).trans ?_
  by_contra! hlt
  obtain ⟨b,hb,hb'⟩ := exists_between hlt
  have hf := frequent_positive (m := Jung.count τ X a t)
    ((hne t).mono fun N hN => number_pos (htb N) ha hN) hb'
  have hl : Tendsto (fun N : ℕ => log 2 / (N:ℝ)^2 + C) atTop (𝓝 C) := by
    have h₀ : Tendsto (fun N : ℕ => log 2 / (N:ℝ)^2) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_div_atTop _
    simpa using h₀.add_const C
  have hs := (ChannelSuccess.limit n hr).mul_const b
  obtain ⟨N,⟨hn,hn'⟩,hN,hh,he⟩ := (hf.and_eventually
    ((eventually_gt_atTop 0).and (ht.and (((hs.sub hl).eventually (lt_mem_nhds (show 0 < 1*b-C by linarith))))))).exists
  obtain ⟨s,hw,hcard⟩ := exists_largest (htb N) ha
  change s.card = Jung.count τ X a t N at hcard
  rw [← hcard] at hn hn'
  have hn₁ : 1 ≤ (s.card:ℝ) := by exact_mod_cast hn
  rw [normalized,max_eq_right hn₁] at hn'
  have hd := ChannelTest.bound hp (Finset.card_pos.mp hn) hw
    (hh s (Finset.card_pos.mp hn) hw.1)
  change success n N (√p*a) * log s.card ≤ _ at hd
  have hpos : 0 ≤ success n N (√p*a) := measureReal_nonneg
  have hle := mul_le_mul_of_nonneg_left hn'.le hpos
  rw [← mul_div_assoc] at hle
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  change 0 < success n N (√p*a) * b - (log 2 / (N:ℝ)^2 + C) at he
  refine (not_le.mpr (sub_pos.mp he)) (hle.trans ?_)
  rw [div_le_iff₀ (by positivity : 0 < (N:ℝ)^2),add_mul,div_mul_cancel₀ _ (by positivity),mul_comm C]
  exact hd

end
end Microstates.ChannelProfile
