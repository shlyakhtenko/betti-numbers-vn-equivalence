import Microstates.CocycleScale

namespace Microstates.FlowRate
open Complementation FreeComplements CocycleRates CocycleWeights Laplacian CocycleScale
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1400000
noncomputable section
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)

theorem rescale {F : Finset G} {K : ℝ}
    (ho : weighted (fun h => ∑ g ∈ F, row c g h) ≤ K • generators F) (ε : ℝ) :
    weighted (fun h => ∑ g ∈ F, row (scale c ε) g h) ≤ (ε^2 * K) • generators F := by
  have ht : Summable (fun h => ∑ g ∈ F, row c g h) :=
    (hasSum_sum fun g _ => CocycleRates.mass c g).summable
  simp_rw [rows,← Finset.mul_sum,weighted,mul_smul]
  rw [(Laplacian.summable ht).tsum_const_smul]
  exact smul_le_smul_of_nonneg_left ho (sq_nonneg _)

omit [Group G] in
theorem radical (ε K : ℝ) (F : Finset G) :
    Real.sqrt (ε^2 * K * ∑ a ∈ F, ‖vec (scale c ε) a‖^2) =
      Real.sqrt (K * ∑ a ∈ F, ‖vec c a‖^2) * ε^2 := by
  simp_rw [vectors,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [← Finset.mul_sum,show ∀ y : ℝ, ε^2 * K * (ε^2 * y) = (ε^2)^2 * (K*y) by intro y; ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _),mul_comm]

end
end Microstates.FlowRate
