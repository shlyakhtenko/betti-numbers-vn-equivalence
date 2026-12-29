import Microstates.AsymptoticPacking

/-! A volume bound for a separated subset of an inverse image of a ball.
The regularized commutator will play the role of T. -/
namespace Microstates.Ellipsoid
open Metric MeasureTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem packing (T : E →L[ℝ] E) (hd : LinearMap.det T.toLinearMap ≠ 0)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (S : Finset E)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*r ≤ dist x y)
    (ht : ∀ x ∈ S, ‖T x‖ ≤ R*r) :
    (S.card : ℝ) ≤ |(LinearMap.det T.toLinearMap)⁻¹| * ((‖T‖ + 1) + R) ^ Module.finrank ℝ E := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : ProperSpace E := FiniteDimensional.proper_real E
  let μ : Measure E := Measure.addHaar
  have hp : 0 < (‖T‖ + 1) + R := by positivity
  have hU : (⋃ x ∈ S, ball x r) ⊆ T ⁻¹' ball 0 (((‖T‖ + 1) + R) * r) := by
    intro y hy
    obtain ⟨x,hx,hyx⟩ := Set.mem_iUnion₂.mp hy
    rw [Set.mem_preimage,mem_ball,dist_zero_right,add_mul]
    have he := mul_lt_mul_of_pos_left (mem_ball.mp hyx) (by positivity : 0 < ‖T‖ + 1)
    rw [dist_eq_norm] at he
    calc
      _ ≤ ‖T y - T x‖ + ‖T x‖ := norm_le_norm_sub_add _ _
      _ < _ := add_lt_add_of_lt_of_le (by rw [← map_sub]; exact (T.le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt he)) (ht x hx)
  have hdis : (S : Set E).PairwiseDisjoint (fun x => ball x r) :=
    fun x hx y hy h => ball_disjoint_ball (by rw [← two_mul]; exact hs x hx y hy h)
  have hf : μ (T ⁻¹' ball 0 (((‖T‖ + 1) + R) * r)) ≠ ⊤ := by
    rw [μ.addHaar_preimage_continuousLinearMap hd]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hm := measureReal_mono (μ := μ) hU hf
  rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at hm
  simp_rw [μ.addHaar_real_ball_center _ r] at hm
  rw [Finset.sum_const,nsmul_eq_mul,measureReal_def μ (T ⁻¹' _),
    μ.addHaar_preimage_continuousLinearMap hd,μ.addHaar_ball_mul_of_pos _ hp,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (by positivity),← mul_assoc] at hm
  exact le_of_mul_le_mul_right hm
    (ENNReal.toReal_pos (measure_ball_pos μ 0 hr).ne' measure_ball_lt_top.ne)

end
end Microstates.Ellipsoid
