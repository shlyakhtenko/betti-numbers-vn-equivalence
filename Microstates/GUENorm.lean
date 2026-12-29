import Microstates.JointProbability
import Microstates.MatrixCoefficient
import Microstates.OperatorNet
import Microstates.GaussianTail
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Microstates.GUENorm
open MeasureTheory Filter Topology MatrixTuple MatrixCoefficient GUE PackingReduction
open scoped GaussianPacking Matrix.Norms.L2Operator

theorem cost (N : ℕ) :
    (9:ℝ) ^ Module.finrank ℝ (Vec N) * 9 ^ Module.finrank ℝ (Vec N) *
      Real.exp (-32 * N) ≤ Real.exp (-16 * N) := by
  have hd : Module.finrank ℝ (Vec N) = 2*N := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (Vec N), Complex.finrank_real_complex]
    simp [Vec]
  have h : (9:ℝ) ≤ Real.exp 4 := by
    have hh := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 4
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    linarith
  rw [hd,← pow_add]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h _)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith

theorem tail {m N : ℕ} (hN : 0 < N) (i : Fin m) :
    (law N).real {ω | ¬ ‖matrix (first sampleMatrix m N ω) i‖ ≤ 16} ≤ Real.exp (-16 * N) := by
  obtain ⟨S,hs,hn⟩ := OperatorNet.exists_net (H := Vec N)
  let E (p : Vec N × Vec N) := {ω | 8 < test i p.1 p.2 (first sampleMatrix m N ω)}
  have hsub : {ω | ¬ ‖matrix (first sampleMatrix m N ω) i‖ ≤ 16} ⊆ ⋃ p ∈ S ×ˢ S, E p := by
    intro ω hω
    by_contra h
    apply hω
    have ht := OperatorNet.bound hs (op (matrix (first sampleMatrix m N ω) i))
      (by norm_num : (0:ℝ) ≤ 8) (fun u hu v hv => le_of_not_gt fun hgt =>
        h (Set.mem_iUnion₂.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,hgt⟩))
    norm_num at ht
    exact ht
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _p ∈ S ×ˢ S, Real.exp (-32 * N) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
      exact GaussianTail.sample hN (law_first m N) _ (test_norm hN i (hs.1 _ hu) (hs.1 _ hv))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hn)
        (Real.exp_pos _).le).trans (cost N)

theorem cutoff {R : ℝ} (hr : 16 ≤ R) : JointProbability.normControl R := by
  intro j
  have ht : Tendsto (fun N : ℕ => Real.exp (-16 * (N:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
      (by norm_num : (-16:ℝ) < 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  refine le_trans (measureReal_mono ?_) (tail hN (Fin.last j))
  intro ω hω h
  exact hω (le_trans h hr)

end Microstates.GUENorm
