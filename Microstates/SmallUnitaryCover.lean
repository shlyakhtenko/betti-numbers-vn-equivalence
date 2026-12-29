import Microstates.OrbitDecoder

namespace Microstates.SmallUnitaryCover
open MatrixTuple MatrixSize RelativeUnitary Metric Clouds AsymptoticPacking
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ}

theorem coarse (N : ℕ) [NeZero N] :
    ∃ T : Finset (Mat N), (T : Set (Mat N)) ⊆ (unitary (Mat N) : Set (Mat N)) ∧
      (T.card : ℝ) ≤ 289 ^ (N^2) ∧ ∀ u : unitary (Mat N), ∃ c ∈ T, ‖(u : Mat N)-(c : Mat N)‖ ≤ 1/8 := by
  letI : ProperSpace (Mat N) := FiniteDimensional.proper_real _
  have hu : (unitary (Mat N) : Set (Mat N)) ⊆ closedBall 0 1 := by
    intro u h
    rw [mem_closedBall,dist_zero_right]
    exact (CStarRing.norm_coe_unitary (⟨u,h⟩ : unitary (Mat N))).le
  have ht := (isCompact_closedBall (0 : Mat N) 1).totallyBounded.subset hu
  have hr : (0:ℝ) < 1/16 := by norm_num
  obtain ⟨T,hT,he⟩ := exists_largest ht hr
  refine ⟨T,hT.1,?_,fun u => ?_⟩
  · rw [he]
    refine (packing_upper hr (by norm_num) hu).trans_eq ?_
    have hd : Module.finrank ℝ (Mat N) = 2 * N^2 := by
      rw [← Module.finrank_mul_finrank ℝ ℂ]
      simp [Mat,Module.finrank_matrix,sq]
    rw [hd,pow_mul]
    norm_num
  obtain ⟨c,hc,h⟩ := covers ht hr hT he (y := (u : Mat N)) u.property
  rw [dist_eq_norm] at h
  exact ⟨c,hc,by linarith⟩

end
end Microstates.SmallUnitaryCover
