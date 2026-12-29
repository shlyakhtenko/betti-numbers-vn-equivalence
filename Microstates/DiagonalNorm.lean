import Microstates.CocycleDerivative
import Microstates.Regular

namespace Microstates.DiagonalNorm
open CocycleDerivative Complementation RealCocycle
open scoped InnerProductSpace
noncomputable section
variable {G A H : Type*} [Group G] [Ring A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : G →* A) (s : A) (J : A →ₗ[ℂ] H)
local notation "W" => GroupHilbert G

theorem delta : diagonal u s (groupDelta 1) = s := by
  classical
  have h : Function.support (fun k : G => groupDelta 1 k • (u k * s * u k⁻¹)) ⊆
      (↑({1} : Finset G) : Set G) := by
    intro k hk
    by_contra hn
    have ne : k ≠ 1 := by simpa using hn
    exact hk (by simp [groupDelta_eq_single,ne])
  rw [diagonal,finsum_eq_sum_of_support_subset _ h]
  simp [groupDelta_eq_single]

theorem sub_delta {v : W} (hv : finite v) :
    finite (v - groupDelta 1) ∧ diagonal u s (v - groupDelta 1) = diagonal u s v - s := by
  classical
  have h : finite (groupDelta (G := G) 1) := by
    apply Set.Finite.subset (Set.finite_singleton (1 : G))
    intro k hk
    by_contra hn
    exact hk (by simp [groupDelta_eq_single,show k ≠ 1 from hn])
  have hf : finite (v - groupDelta 1) := by
    rw [sub_eq_add_neg,← neg_one_smul ℂ (groupDelta (G := G) 1)]
    exact RealCocycle.add hv (scale _ h)
  refine ⟨hf,eq_sub_iff_add_eq.mpr ?_⟩
  have e := plus u s hf h
  rwa [sub_add_cancel,delta,eq_comm] at e

theorem estimate {v : W} (hv : finite v) (r : ℝ) (hr : 0 ≤ r)
    (ho : ∀ i j, i ≠ j → ⟪J (u i * s * u i⁻¹),J (u j * s * u j⁻¹)⟫_ℂ = 0)
    (hn : ∀ i, ‖J (u i * s * u i⁻¹)‖ = r) :
    ‖J (diagonal u s v)‖ = r * ‖v‖ := by
  classical
  let x := fun i => v i • J (u i * s * u i⁻¹)
  have h : ∑ i ∈ hv.toFinset, ‖v i‖^2 = ‖v‖^2 := by
    apply HasSum.unique _ (Regular.square_sum v)
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have e : v i = 0 := by simpa [Set.Finite.mem_toFinset,Function.mem_support] using hi
    simp [e]
  rw [expansion u s hv,map_sum]
  simp only [map_smul]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  change ‖∑ i ∈ hv.toFinset, x i‖^2 = _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  rw [map_sum]
  rw [mul_pow,← h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
  · rw [inner_self_eq_norm_sq]; simp only [x,norm_smul,hn,mul_pow,mul_comm]
  · intro j _ hj
    simp [x,inner_smul_left,inner_smul_right,ho i j hj.symm]

end
end Microstates.DiagonalNorm
