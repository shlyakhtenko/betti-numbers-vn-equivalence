import CStarAbsorption.ScalarCoefficientData
import CStarAbsorption.RealPrefixWitness
import CStarAbsorption.UniformScalarData

/-! # Small cocycles in the finite coefficient model used by the corrected derivation -/
namespace CStarAbsorption
open Complementation
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem finiteCoboundary_error_norm {ι : Type*} (i : ι)
    (x : FreeGroup ι →₀ ℝ) (w : FreeGroup ι) :
    ‖realFiniteVector (FreeGroup ι)
      (finiteSupportFreeCocycle (finiteCoboundaryGeneratorData i x) w - Finsupp.single 1 1)‖ =
      ‖realFiniteCoboundaryCocycle i x w - groupDelta 1‖ :=
  realFiniteVector_delta_distance (finiteSupportFreeCocycle (finiteCoboundaryGeneratorData i x) w)

theorem exists_small_coboundary_coefficient_data {ι : Type*} [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (η : ℝ) (hη : 0 < η) :
    ∃ (x : FreeGroup ι →₀ ℝ) (w : FreeGroup ι), w ≠ 1 ∧
      ‖realFiniteVector (FreeGroup ι) x‖ < η ∧
      ‖realFiniteVector (FreeGroup ι)
        (finiteSupportFreeCocycle (finiteCoboundaryGeneratorData a x) w - Finsupp.single 1 1)‖ < η :=
  (exists_small_real_finite_cocycle a b hab η hη).elim (fun x hx =>
    hx.elim (fun w hw => ⟨x, w, hw.1, hw.2.1,
      (finiteCoboundary_error_norm a x w).trans_lt hw.2.2⟩))

theorem exists_small_weighted_coboundary_data {ι : Type*} [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (B C ε : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ (x : FreeGroup ι →₀ ℝ) (w : FreeGroup ι), w ≠ 1 ∧
      ‖realFiniteVector (FreeGroup ι)
        (finiteSupportFreeCocycle (finiteCoboundaryGeneratorData a x) w - Finsupp.single 1 1)‖ < 1/4 ∧
      B*‖realFiniteVector (FreeGroup ι) x‖ < ε ∧
      C*‖realFiniteVector (FreeGroup ι)
        (finiteSupportFreeCocycle (finiteCoboundaryGeneratorData a x) w - Finsupp.single 1 1)‖ < ε :=
  (exists_common_positive_tolerance B C ε hB hC hε).elim (fun η hη =>
    (exists_small_coboundary_coefficient_data a b hab η hη.1).elim (fun x hx =>
      hx.elim (fun w hw => ⟨x, w, hw.1, hw.2.2.trans hη.2.1,
        (mul_le_mul_of_nonneg_left hw.2.1.le hB).trans_lt hη.2.2.1,
        (mul_le_mul_of_nonneg_left hw.2.2.le hC).trans_lt hη.2.2.2⟩)))

theorem scalar_comparison_constant_nonneg (c : (ℤ × ℤ) →₀ ℂ)
    (p : ℤ →₀ ℂ) (q : torusCharacterAlgebra) :
    0 ≤ 8*torusCoefficientMass c*(∑ n ∈ p.support, ‖p n‖ * (n.natAbs : ℝ)) +
      16*torusCoefficientMass c*‖characterMarginal q.val‖ := by
  have hA := torusCoefficientMass_nonneg c
  positivity

theorem exists_scalar_and_small_cocycle_data {ι : Type*} [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : torusCharacterAlgebra) (c : (ℤ × ℤ) →₀ ℂ) (p : ℤ →₀ ℂ)
      (x : FreeGroup ι →₀ ℝ) (w : FreeGroup ι),
      bundledCharacterSynthesis c = q ∧
      circleCharacterSynthesis p = characterMarginal q.val ∧
      (∀ z, (q.val z).im = 0) ∧ (∀ z, q.val z.swap = -q.val z) ∧
      w ≠ 1 ∧
      ‖realFiniteVector (FreeGroup ι)
        (finiteSupportFreeCocycle (finiteCoboundaryGeneratorData a x) w - Finsupp.single 1 1)‖ < 1/4 ∧
      16*torusCoefficientMass c*‖realFiniteVector (FreeGroup ι) x‖ < ε/2 ∧
      (8*torusCoefficientMass c*(∑ n ∈ p.support, ‖p n‖ * (n.natAbs : ℝ)) +
        16*torusCoefficientMass c*‖characterMarginal q.val‖) *
        ‖realFiniteVector (FreeGroup ι)
          (finiteSupportFreeCocycle (finiteCoboundaryGeneratorData a x) w - Finsupp.single 1 1)‖ < ε/2 ∧
      rowColumnSize (FreeGroup ι)
        (representedCoreDerivative (coarseInnerDerivation _ (polynomialTensorSynthesis w c))
          (polynomialKernelMarginal w q) - 1) < ε/2 :=
  (exists_uniform_scalar_coefficient_data (FreeGroup ι) (ε/2) (by positivity)).elim (fun q hq =>
    hq.elim (fun c hc => hc.elim (fun p hdata =>
      (exists_small_weighted_coboundary_data a b hab (16*torusCoefficientMass c)
        (8*torusCoefficientMass c*(∑ n ∈ p.support, ‖p n‖ * (n.natAbs : ℝ)) +
          16*torusCoefficientMass c*‖characterMarginal q.val‖) (ε/2)
        (mul_nonneg (by norm_num) (torusCoefficientMass_nonneg c))
        (scalar_comparison_constant_nonneg c p q) (by positivity)).elim (fun x hx =>
          hx.elim (fun w hw =>
            ⟨q, c, p, x, w, hdata.1, hdata.2.1, hdata.2.2.1, hdata.2.2.2.1,
              hw.1, hw.2.1, hw.2.2.1, hw.2.2.2,
              hdata.2.2.2.2 w (freeGroup_nontrivial_infiniteOrder w hw.1)⟩)))))

end CStarAbsorption
