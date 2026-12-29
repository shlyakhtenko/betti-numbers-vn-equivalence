import Microstates.Isonormal
import Microstates.DistanceTest
import Microstates.RotationEstimate

/-!
# Schoenberg's kernel and the scalar rotation estimate

Guichardet's exponential vectors give the Gaussian kernel on any real Hilbert
space. A cocycle turns that kernel into a function of the group difference,
so one can apply the maximal inequality directly to the scalar error.
-/

namespace Microstates.Schoenberg

open MeasureTheory GaussianAction RotationEstimate
open scoped RealInnerProductSpace Microstates.ProductOrder

variable {G H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Gram positivity for arbitrary index sets, tested on finitely supported vectors. -/
theorem gram (v : G → H) : (Matrix.of fun g h => ⟪v g, v h⟫).PosSemidef := by
  constructor
  · apply Matrix.ext
    intro i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact real_inner_comm _ _
  intro z
  have hp := real_inner_self_nonneg (x := ∑ i ∈ z.support, z i • v i)
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right] at hp
  rw [Finset.sum_comm] at hp
  simpa only [Finsupp.sum, Matrix.of_apply, star_trivial, mul_assoc, mul_left_comm,
    mul_comm] using hp

variable [CompleteSpace H]

/-- The kernel exp(−s‖x−y‖²) is the Gram matrix of normalized exponential vectors. -/
theorem gaussian (c : G → H) {s : ℝ} (hs : 0 ≤ s) :
    (Matrix.of fun g h => Real.exp (-(s * ‖c g - c h‖ ^ 2))).PosSemidef := by
  obtain ⟨ν, _, hadd, hlaw, _⟩ := Isonormal.invariant_law H
  let x (g : G) := Real.sqrt (2 * s) • c g
  let f (g : G) := Overlap.vector coord (x g)
  have hf (g : G) : MemLp (f g) 2 ν := by
    have hm : Measurable (f g) := ((measurable_coord _).sub measurable_const).exp
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    exact Integrable.of_integral_ne_zero ((Overlap.vector_unit hadd hlaw (x g)).trans_ne one_ne_zero)
  let v (g : G) := (hf g).toLp (f g)
  have hv (g h : G) : ⟪v g, v h⟫ = Real.exp (-(s * ‖c g - c h‖ ^ 2)) := by
    calc
      _ = ∫ ω, f g ω * f h ω ∂ν := by
        rw [MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        filter_upwards [(hf g).coeFn_toLp, (hf h).coeFn_toLp] with ω hg hh
        change inner ℝ (v g ω) (v h ω) = _
        unfold v
        rw [hg, hh, RCLike.inner_apply]
        simp [mul_comm]
      _ = Real.exp (-(‖x g - x h‖ ^ 2) / 2) := Overlap.vector_gram hadd hlaw _ _
      _ = _ := by
        unfold x
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          Real.sq_sqrt (by positivity : 0 ≤ 2 * s)]
        congr 1
        ring
  simp_rw [← hv]
  exact gram v

variable [Group G] {c : G → H}
  (hc : ∀ g h, ‖c g - c h‖ = ‖c (g⁻¹ * h)‖)

include hc in
theorem kernel {s : ℝ} (hs : 0 ≤ s) :
    (Matrix.of fun g h => Real.exp (-(s * ‖c (g⁻¹ * h)‖ ^ 2))).PosSemidef := by
  simp_rw [← hc]
  exact gaussian c hs

omit [CompleteSpace H] in
theorem of_cocycle (ρ : G →* H ≃ₗᵢ[ℝ] H) (h : ∀ g k, c (g * k) = c g + ρ g (c k))
    (g k : G) : ‖c g - c k‖ = ‖c (g⁻¹ * k)‖ := by
  have he := h g (g⁻¹ * k)
  rw [mul_inv_cancel_left] at he
  rw [norm_sub_rev, he, add_sub_cancel_left, LinearIsometryEquiv.norm_map]

variable {μ : G → ℝ} {F : Finset G} {K : ℝ}
set_option synthInstance.maxHeartbeats 120000

include hc in
/-- The pointwise estimate needed in RotationEstimate.total_sq. -/
theorem estimate (hμ : Summable μ) (h : Laplacian.weighted μ ≤ K • Laplacian.generators F)
    (s : ℝ) (hs : 0 ≤ s) :
    weighted μ (fun g => ‖c g‖ ^ 2) s ≤ K * ∑ g ∈ F, defect (‖c g‖ ^ 2) s := by
  let q (g : G) := defect (‖c g‖ ^ 2) s
  have hz : ‖c 1‖ = 0 := by simpa using (hc 1 1).symm
  have h1 : q 1 = 0 := by simp [q, defect, hz]
  have hp : (Matrix.of fun g k => 1 - q (g⁻¹ * k)).PosSemidef := by
    simp only [q, defect, sub_sub_cancel]
    exact kernel hc hs
  exact (DistanceTest.estimate hμ h q h1 hp).2.2

include hc in
/-- The integrated quadratic error bound follows from the maximal inequality
and the squared-error identity alone. -/
theorem rotation_sq (hμ : Summable μ) (hp : ∀ g, 0 ≤ μ g) (hK : 0 ≤ K)
    (h : Laplacian.weighted μ ≤ K • Laplacian.generators F)
    {t : ℝ} (ht : 0 ≤ t) {ε : G → ℝ}
    (hito : ∑ g ∈ F, ε g ^ 2 =
      2 * ∫ s in (0 : ℝ)..t, weighted μ (fun g => ‖c g‖ ^ 2) s) :
    ∑ g ∈ F, ε g ^ 2 ≤ K * t ^ 2 * ∑ g ∈ F, ‖c g‖ ^ 2 :=
  total_sq hμ hp (fun _ => sq_nonneg _) hK (estimate hc hμ h) ht hito

end Microstates.Schoenberg
