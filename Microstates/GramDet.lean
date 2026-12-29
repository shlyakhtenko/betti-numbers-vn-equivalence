import Microstates.RegularizedLog
import Microstates.OrbitSpread
import Mathlib.LinearAlgebra.Determinant

namespace Microstates.GramDet
open Filter Topology Set MeasureTheory Real SpectralTransfer RankStability
open ContinuousLinearMap Module MatrixTuple GaussianPacking
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (Q : E →L[ℝ] F) (T : E →L[ℝ] E) {r : ℝ}

theorem product (he : ∀ x, T x = r • x + adjoint Q (Q x)) :
    LinearMap.det T.toLinearMap = ∏ i, (r + singularSq Q i) := by
  let h := Q.isPositive_adjoint_comp_self.isSymmetric
  let b := (h.eigenvectorBasis rfl).toBasis
  have hb (i) : adjoint Q (Q (b i)) = singularSq Q i • b i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using h.apply_eigenvectorBasis rfl i
  have ha : LinearMap.toMatrix b b T.toLinearMap = Matrix.diagonal (fun i => r + singularSq Q i) := by
    ext i j
    rw [LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe,he,hb,← add_smul]
    by_cases hij : i = j <;> simp [hij]
  rw [← LinearMap.det_toMatrix b,ha,Matrix.det_diagonal]

theorem estimate {N : ℕ} {b : ℝ} (hn : 0 < N) (hr : 0 < r)
    (he : ∀ x, T x = r • x + adjoint Q (Q x))
    (hl : b ≤ ((N : ℝ)^2)⁻¹ * ∑ i, log (r + singularSq Q i)) :
    LinearMap.det T.toLinearMap ≠ 0 ∧
      |(LinearMap.det T.toLinearMap)⁻¹| ≤ exp (-b) ^ (N^2) := by
  have hp (i) : 0 < r + singularSq Q i :=
    add_pos_of_pos_of_nonneg hr (singularSq_mem Q le_rfl i).1
  rw [product Q T he]
  have h := Finset.prod_pos (s := Finset.univ) fun i _ => hp i
  refine ⟨h.ne',?_⟩
  rw [abs_of_pos (inv_pos.mpr h),← exp_log (inv_pos.mpr h),← exp_nat_mul,
    exp_le_exp,log_inv,log_prod (fun i _ => (hp i).ne')]
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hl
  push_cast
  linarith

variable {A : Type*} [NormedRing A] [Algebra ℂ A] {n : ℕ} (τ : A →ₗ[ℂ] ℂ)
    (X : Fin n → A) {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem control (P : Family n 1) {M : ℝ}
    (he : ∀ N (x : Space n N) y, DoubleComm.lap x y = adjoint (P N x) (P N x y))
    (hm : GramMoments τ X (Jung.cutoff X) P μ)
    (hs : ∀ᵐ t ∂μ, t ∈ Ioc 0 (M^2))
    (hi : Integrable (fun t => log (max t 0)) μ)
    (hq : ∀ᶠ z in accurate τ X (Jung.cutoff X), ‖P z.1 z.2‖ ≤ M) :
    OrbitSpread.Control τ X := by
  let b := (∫ x, log (max x 0) ∂μ) - 1
  refine ⟨exp (-b),exp_pos _,?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  have ha : Moments (accurate τ X (Jung.cutoff X)) (fun z => ((z.1 : ℝ) ^ 2)⁻¹)
      (fun z => singularSq (P z.1 z.2)) μ := by
    intro k
    simpa only [gramMoment_eq_sum, div_eq_inv_mul] using hm k
  have hl := RegularizedLog.lower ha hs (hq.mono fun z hz => singularSq_mem _ hz)
    (Eventually.of_forall fun _ => by positivity) hi (show 0 < r from hr)
  obtain ⟨i,hh⟩ := (eventually_accurate τ X (Jung.cutoff X)).mp hl
  refine ⟨i,?_⟩
  filter_upwards [hh,eventually_gt_atTop 0] with N hN hn
  intro x hx
  exact estimate (P N x) _ hn hr (fun y => congrArg (r • y + ·) (he N x y)) (hN x hx)

end
end Microstates.GramDet
