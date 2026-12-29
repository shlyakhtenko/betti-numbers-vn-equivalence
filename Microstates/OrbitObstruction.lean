import Microstates.MatrixTrace

/-! A family with summable translation-invariant Gram coefficients cannot
have a common nonzero component along a fixed unit vector on an infinite group. -/
namespace Microstates.OrbitObstruction
open scoped InnerProductSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Group G]

theorem finite (x : G → H) (v : H) (hv : ‖v‖ = 1) {z : ℂ}
    (hz : z ≠ 0) (fixed : ∀ g, ⟪v, x g⟫_ℂ = z) {k : G → ℂ}
    (gram : ∀ g h, ⟪x g,x h⟫_ℂ = k (g⁻¹*h)) (hs : Summable k) : Finite G := by
  classical
  by_contra! h
  letI : Infinite G := h
  let B := ∑' g, ‖k g‖
  have hp : 0 < ‖z‖^2 := pow_pos (norm_pos_iff.mpr hz) _
  obtain ⟨n,hn⟩ := exists_nat_gt (B / ‖z‖^2)
  obtain ⟨s,he⟩ := Infinite.exists_subset_card_eq G n
  have hn' : B < (n:ℝ) * ‖z‖^2 := (div_lt_iff₀ hp).mp hn
  have pos : 0 < (n:ℝ) := lt_of_le_of_lt
    (div_nonneg (tsum_nonneg fun _ => norm_nonneg _) hp.le) hn
  have lower := norm_inner_le_norm (𝕜 := ℂ) v (∑ g ∈ s, x g)
  rw [hv, one_mul, inner_sum] at lower
  simp only [fixed, Finset.sum_const, he, ← Nat.cast_smul_eq_nsmul ℝ,
    norm_smul, Real.norm_natCast] at lower
  have upper : ‖∑ g ∈ s, x g‖^2 ≤ n * B := by
    rw [@norm_sq_eq_re_inner ℂ, sum_inner]
    change (∑ g ∈ s, ⟪x g,∑ h ∈ s, x h⟫_ℂ).re ≤ _
    rw [Complex.re_sum, ← he, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [inner_sum]
    apply (Complex.re_le_norm _).trans
    apply (norm_sum_le _ _).trans
    simp only [gram]
    rw [← Finset.sum_image (f := fun a => ‖k a‖) (g := fun a => g⁻¹*a)
      (Set.injOn_of_injective (mul_right_injective g⁻¹))]
    exact hs.norm.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  have b := (pow_le_pow_left₀ (by positivity) lower 2).trans upper
  rw [mul_pow, sq (n:ℝ),mul_assoc] at b
  exact (not_lt_of_ge (le_of_mul_le_mul_left b pos)) hn'

end Microstates.OrbitObstruction
