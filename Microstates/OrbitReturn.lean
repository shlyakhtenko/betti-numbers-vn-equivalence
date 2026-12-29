import Microstates.OrbitNet

namespace Microstates.OrbitReturn
open MatrixTuple OrbitRate OrbitNet Metric Clouds AsymptoticPacking Real Filter Topology MicrostateProfile
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem bound {N a b : ℕ} (hn : 0 < N) {C r : ℝ} (hc : 1 ≤ C) (hr : 0 < r) (hs : r ≤ 1)
    (h : (a:ℝ) ≤ b * (C/r)^(N^2)) :
    normalized N a ≤ normalized N b + log C + |log r| := by
  have hp : 0 < C := one_pos.trans_le hc
  have hu : 1 ≤ (C/r)^(N^2) :=
    one_le_pow₀ ((one_le_div hr).mpr (hs.trans hc))
  have hl : max 1 (a:ℝ) ≤ max 1 (b:ℝ) * (C/r)^(N^2) := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hu
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hk := log_le_log (by positivity) hl
  rw [log_mul (by positivity) (by positivity),log_pow,log_div hp.ne' hr.ne',Nat.cast_pow] at hk
  rw [normalized,normalized,abs_of_nonpos (log_nonpos hr.le hs)]
  have hN : (0:ℝ) < (N:ℝ)^2 := by positivity
  field_simp
  linarith only [hk]

variable {A : Type*} [NormedRing A] [Algebra ℂ A] {n : ℕ}
  (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A)

theorem one (hne : Approximable τ X (Jung.cutoff X)) (hb : OrbitRate.Bounded τ X) :
    OneBounded.Tuple τ X := by
  obtain ⟨B,hB⟩ := hb
  let R := Jung.cutoff X
  have hR : 0 ≤ R := le_trans (by norm_num) (Jung.cutoff_ge X)
  let C := 243 * (16 * cost n R)
  have hc : 1 ≤ C := by
    have h : 0 ≤ (n:ℝ) * (2*R) := by positivity
    unfold C cost
    linarith
  refine ⟨B + log C,?_⟩
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin,hsmall] with r hr hs
  change 0 < r at hr
  obtain ⟨t,ht⟩ := hB (r/4) (by positivity)
  rw [Jung.packing_eq τ X hne hr]
  refine (AsymptoticPacking.profile_le _ (MicrostateProfile.bounded τ X hR hr) t).trans ?_
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _
    (.of_forall fun N => normalized_nonneg _ _))
  filter_upwards [ht,eventually_gt_atTop 0] with N hN hn
  haveI : NeZero N := ⟨hn.ne'⟩
  have he := (isCompact_closedBall (0 : Space n N) _).totallyBounded.subset
    (cutoff_ball τ X hR t N)
  obtain ⟨S,hS,heq⟩ := exists_largest he hr
  obtain ⟨T,hT,hsep,hcard⟩ := OrbitNet.compare hr hs.le hR (fun _ hx => hx.1) S hS
  have h := hN T (Set.Subset.trans (Finset.coe_subset.mpr hT) hS.1) hsep
  change normalized N (number r (microstates τ X R t N)) ≤ _
  rw [← heq]
  exact (bound hn hc hr hs.le hcard).trans (by linarith)

end
end Microstates.OrbitReturn
