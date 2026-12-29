import Microstates.ComplexAction
import Microstates.OrderTransfer
import Microstates.PositiveKernel

/-! Test the maximal order on real orthogonal representations and on
normalized real positive definite functions. -/
namespace Microstates.DistanceTest

open Laplacian Displacement
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {G : Type*} [Group G] {μ : G → ℝ} {K : ℝ} {F : Finset G}

/-- Displacements detect the order in the maximal algebra in both directions. -/
theorem order_iff (hs : Summable μ) :
    weighted μ ≤ K • generators F ↔
      ∀ ψ : G → ℝ, IsTest ψ → (∑' g, ψ g * μ g) ≤ K * ∑ h ∈ F, ψ h := by
  refine ⟨?_, of_tests hs⟩
  rintro h ψ ⟨E,n,i,c,ρ,x,hx⟩
  obtain ⟨V,_,_,_,π,z,he⟩ := ComplexAction.exists_action ρ x
  simp_rw [hx, ← he]
  exact le_trans (le_of_eq (tsum_congr fun g => mul_comm _ _)) (OrderTransfer.vector_le hs h π z)

/-- It suffices to identify the matrix coefficient 1 − q(g). -/
theorem estimate (hs : Summable μ) (h : weighted μ ≤ K • generators F)
    (q : G → ℝ) (h1 : q 1 = 0)
    (hp : (Matrix.of fun g h => 1 - q (g⁻¹ * h)).PosSemidef) :
    (∀ g, q g⁻¹ = q g) ∧ Summable (fun g => μ g * q g) ∧
    (∑' g, μ g * q g) ≤ K * ∑ g ∈ F, q g := by
  have ht := PositiveKernel.isTest (fun g => 1 - q g) (by simp [h1]) hp
  simp only [sub_sub_cancel] at ht
  have htest := (order_iff hs).mp h _ ht
  obtain ⟨hn,C,hC⟩ := OneVector.bounds ht
  refine ⟨?_, ?_, ?_⟩
  · intro g
    have he := hp.1.apply 1 g
    simp only [Matrix.of_apply, star_trivial, inv_one, one_mul, mul_one] at he
    linarith
  · apply Summable.of_norm_bounded (hs.norm.mul_right C)
    intro g
    have hn' : 0 ≤ q g := by linarith [hn g]
    rw [norm_mul, Real.norm_of_nonneg hn']
    exact mul_le_mul_of_nonneg_left (by linarith [hC g]) (norm_nonneg _)
  · simp_rw [mul_assoc, mul_comm (q _) (μ _)] at htest
    rw [tsum_mul_left, ← Finset.mul_sum, mul_left_comm K] at htest
    exact le_of_mul_le_mul_left htest (by norm_num)

end Microstates.DistanceTest
