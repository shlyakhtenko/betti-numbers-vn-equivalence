import Microstates.OrbitMotion
import Microstates.DoubleComm

namespace Microstates.OrbitSpread
open MatrixTuple GUE OrbitGaussian OrbitMotion OrbitRate RelativeUnitary DoubleComm
open MeasureTheory Filter Topology MicrostateProfile
open scoped Matrix.Norms.L2Operator GaussianPacking
noncomputable section
variable {n N : ℕ} {B r D : ℝ}

def cost (n : ℕ) (B D : ℝ) :=
  D * (1 + n * (2*B)^2 + 1 + 2*(1+n*(2*B*8))) * Real.sqrt (Real.exp 1) * 512 * 2

theorem small (hn : 0 < N) (hr : 0 < r) (hs : r ≤ 1) (hb : 0 ≤ B) (hd : 0 < D)
    (x : Space n N) (hx : ∀ i, ‖matrix x i‖ ≤ B)
    (hT : LinearMap.det (regular x r).toLinearMap ≠ 0)
    (hD : |(LinearMap.det (regular x r).toLinearMap)⁻¹| ≤ D ^ (N^2)) (z : Space n N) :
    (law N).real {ω | ω ∈ good N ∧ dist (Z x ω) z < 2*r} ≤ (cost n B D * r)^(N^2) := by
  let s := {ω | ω ∈ good N ∧ dist (Z x ω) z < 2*r}
  change (law N).real s ≤ _
  by_cases h : s.Nonempty
  · obtain ⟨η,hη,hz⟩ := h
    apply OrbitPacking.fiber hn hr (show 0 < 1+(n:ℝ)*(2*B*8) by positivity)
      (show (0:ℝ) < 512 by norm_num) (regular x r) hT hD (op_bound x hb hx hr hs)
      (fun ω => field (V η ω)) (K := 1)
    · exact fun ω hω => field_norm (close hη hω.1)
    · rintro ω ⟨hω,hw⟩
      let y := field (V η ω)
      have he := estimate x hb hx y (D := 8*r) (by
        intro i
        refine (comm_field (X := matrix x i) (hermitian x i).eq (V η ω)).trans ?_
        linarith only [difference x η ω i,dist_triangle_right (Z x η) (Z x ω) z,hz,hw])
      change ‖r • y + lap x y‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg hr.le]
      have hy : ‖y‖ ≤ 1 := field_norm (close hη hω)
      linarith only [he,mul_le_mul_of_nonneg_left hy hr.le]
    · exact fun ω hω ξ hξ => OrbitMotion.inverse hη hω.1 hξ.1
  · rw [Set.not_nonempty_iff_eq_empty.mp h,measureReal_empty]
    unfold cost
    positivity

variable {A : Type*} [NormedRing A] [Algebra ℂ A] (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A)

/-- A bound on the regularized determinant at each fixed scale.
The microstate tolerance may depend on the scale. -/
def Control : Prop :=
  ∃ D > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ t : Tolerance, ∀ᶠ N : ℕ in atTop,
    ∀ x ∈ microstates τ X (Jung.cutoff X) t N,
      LinearMap.det (regular x r).toLinearMap ≠ 0 ∧
        |(LinearMap.det (regular x r).toLinearMap)⁻¹| ≤ D ^ (N^2)

theorem spread (h : Control τ X) : Spread τ X := by
  obtain ⟨D,hd,h⟩ := h
  have hb : 0 ≤ Jung.cutoff X := le_trans (by norm_num) (Jung.cutoff_ge X)
  refine ⟨cost n (Jung.cutoff X) D,by unfold cost; positivity,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,h,
    (gt_mem_nhds zero_lt_one).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with r hr ht hs
  obtain ⟨t,ht⟩ := ht
  refine ⟨t,?_⟩
  filter_upwards [ht,eventually_gt_atTop 0] with N hN hn
  exact ⟨Z,fun x hx => ⟨fun ω _ => conjugate x ω,
    small hn hr hs.le hb hd x hx.1 (hN x hx).1 (hN x hx).2⟩⟩

theorem bounded (hne : Approximable τ X (Jung.cutoff X))
    (hb : OneBounded.Tuple τ X) (h : Control τ X) : Bounded τ X :=
  OrbitRate.bounded τ X hne hb (spread τ X h)

end
end Microstates.OrbitSpread
