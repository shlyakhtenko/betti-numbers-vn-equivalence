import CStarAbsorption.BoundedStrongCompleteness

/-! Multiplication passes to bounded strong operator limits. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem strongOperator_mul_tendsto (l : Filter I)
    (T R : I → H →L[ℂ] H) (S Q : H →L[ℂ] H)
    (M : ℝ) (hbound : ∀ n, ‖T n‖ ≤ M)
    (hT : ∀ x, Tendsto (fun n => T n x) l (𝓝 (S x)))
    (hR : ∀ x, Tendsto (fun n => R n x) l (𝓝 (Q x))) (x : H) :
    Tendsto (fun n => (T n * R n) x) l (𝓝 ((S * Q) x)) := by
  have hz : Tendsto (fun n => T n (R n x - Q x)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using (((hR x).sub_const (Q x)).norm.const_mul M))
    exact ((T n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _))
  have h := hz.add (hT (Q x))
  simpa only [map_sub, sub_add_cancel, zero_add, ContinuousLinearMap.mul_apply] using h

theorem strongOperator_star_limit (l : Filter I) [l.NeBot]
    (T : I → H →L[ℂ] H) (S Q : H →L[ℂ] H)
    (hT : ∀ x, Tendsto (fun n => T n x) l (𝓝 (S x)))
    (hstar : ∀ x, Tendsto (fun n => star (T n) x) l (𝓝 (Q x))) : Q = star S := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have h1 : Tendsto (fun n => inner ℂ y (star (T n) x)) l
      (𝓝 (inner ℂ y (Q x))) := tendsto_const_nhds.inner (hstar x)
  have h2 : Tendsto (fun n => inner ℂ (T n y) x) l
      (𝓝 (inner ℂ (S y) x)) := (hT y).inner tendsto_const_nhds
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    at h1 ⊢
  exact tendsto_nhds_unique h1 h2

end CStarAbsorption
