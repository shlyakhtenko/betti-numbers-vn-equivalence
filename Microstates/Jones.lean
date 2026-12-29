import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the Jones vector to the distance estimate (3.3)

We separate the two ambient Hilbert spaces. In Lemma 3.3, `H` comes from the basic
construction, `e` is the Jones projection in `H`, and `D` is the closed subspace of `A`
corresponding to the range of conditional expectation. The input `hcorr` is the trace
identity that connects these spaces. The other input is (1.4) tested on vectors of `ρ`.
-/

namespace Microstates.Jones

open scoped InnerProductSpace

variable {𝕜 A : Type*} [RCLike 𝕜] [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
  (D : Submodule 𝕜 A) [D.HasOrthogonalProjection]

/-- The norm of the orthogonal residual is the distance from the whole subspace. -/
theorem distance (v : A) :
    Metric.infDist v (D : Set A) = ‖v - D.starProjection v‖ := by
  apply le_antisymm
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (D.orthogonalProjection v).property
  rw [Metric.le_infDist ⟨0, D.zero_mem⟩]
  intro y hy
  have h := Dᗮ.norm_starProjection_apply_le (v - y)
  rw [map_sub, Submodule.starProjection_orthogonal_apply_eq_zero (K := D) hy,
    sub_zero, Submodule.starProjection_orthogonal_val] at h
  exact h.trans_eq (dist_eq_norm _ _).symm

/-- The squared distance of a unit vector is one minus its squared projection norm. -/
theorem distance_sq (v : A) (hv : ‖v‖ = 1) :
    Metric.infDist v (D : Set A) ^ 2 = 1 - ‖D.starProjection v‖ ^ 2 := by
  have h := D.norm_sq_eq_add_norm_sq_starProjection v
  rw [hv, Submodule.starProjection_orthogonal_val] at h
  rw [distance D]
  linarith

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  (V : G → A) (ρ : G →* H ≃ₗᵢ[𝕜] H) (e : H)
  (hV : ∀ g, ‖V g‖ = 1) (he : ‖e‖ = 1)
  (hcorr : ∀ g, RCLike.re ⟪ρ g e, e⟫_𝕜 = ‖D.starProjection (V g)‖ ^ 2)

include hV he hcorr in
/-- Half the squared displacement of the Jones vector measures the squared distance. -/
theorem displacement (g : G) :
    Metric.infDist (V g) (D : Set A) ^ 2 = (1 / 2 : ℝ) * ‖ρ g e - e‖ ^ 2 := by
  rw [distance_sq D _ (hV g), norm_sub_sq (𝕜 := 𝕜), LinearIsometryEquiv.norm_map, he, hcorr]
  ring

include hV he hcorr in
/-- Membership is equivalent to the Jones vector being fixed. -/
theorem mem_iff_fixed (g : G) : V g ∈ D ↔ ρ g e = e := by
  have h := displacement D V ρ e hV he hcorr g
  rw [distance] at h
  constructor
  · intro hg
    rw [Submodule.starProjection_eq_self_iff.mpr hg, sub_self, norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  · intro hg
    rw [hg, sub_self, norm_zero] at h
    exact Submodule.starProjection_eq_self_iff.mp
      (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖V g - D.starProjection (V g)‖ = 0))).symm

include hV he hcorr in
/-- Inverting the group element preserves the distance. -/
theorem symmetric (g : G) :
    Metric.infDist (V g⁻¹) (D : Set A) ^ 2 = Metric.infDist (V g) (D : Set A) ^ 2 := by
  have h : ρ g (ρ g⁻¹ e) = e := by
    change (ρ g * ρ g⁻¹) e = e
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [displacement D V ρ e hV he hcorr, displacement D V ρ e hV he hcorr,
    ← (ρ g).norm_map (ρ g⁻¹ e - e), map_sub, h, norm_sub_rev]

/-- The series in the hypothesis tested on an arbitrary vector also converges. -/
theorem summable_displacement {μ : G → ℝ} (hμ : Summable μ) (hp : ∀ g, 0 ≤ μ g)
    (z : H) : Summable fun g ↦ μ g * ‖ρ g z - z‖ ^ 2 := by
  refine .of_nonneg_of_le (fun g ↦ mul_nonneg (hp g) (sq_nonneg _)) ?_
    (hμ.mul_right ((‖z‖ + ‖z‖) ^ 2))
  intro g
  apply mul_le_mul_of_nonneg_left _ (hp g)
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_sub_le (ρ g z) z) _

omit [Group G] in
include hV in
/-- The series in (3.3) is majorized by the summable weight. -/
theorem summable_distance {μ : G → ℝ} (hμ : Summable μ) (hp : ∀ g, 0 ≤ μ g) :
    Summable fun g ↦ μ g * Metric.infDist (V g) (D : Set A) ^ 2 := by
  refine .of_nonneg_of_le (fun g ↦ mul_nonneg (hp g) (sq_nonneg _)) ?_ hμ
  intro g
  rw [distance_sq D _ (hV g)]
  exact mul_le_of_le_one_right (hp g) (sub_le_self _ (sq_nonneg _))

include hV he hcorr in
/-- Inequality (3.3), obtained by testing the displacement inequality at the Jones vector. -/
theorem estimate {μ : G → ℝ} (hμ : Summable μ) (hp : ∀ g, 0 ≤ μ g)
    (F : Finset G) (K : ℝ)
    (htest : ∀ z : H, (∑' g, μ g * ‖ρ g z - z‖ ^ 2) ≤ K * ∑ g ∈ F, ‖ρ g z - z‖ ^ 2) :
    Summable (fun g ↦ μ g * Metric.infDist (V g) (D : Set A) ^ 2) ∧
      (∑' g, μ g * Metric.infDist (V g) (D : Set A) ^ 2) ≤
        K * ∑ g ∈ F, Metric.infDist (V g) (D : Set A) ^ 2 := by
  refine ⟨summable_distance D V hV hμ hp, ?_⟩
  simp_rw [displacement D V ρ e hV he hcorr]
  simp_rw [mul_left_comm (μ _) (1 / 2 : ℝ)]
  rw [tsum_mul_left, ← Finset.mul_sum, mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (htest e) (by norm_num)

end Microstates.Jones
