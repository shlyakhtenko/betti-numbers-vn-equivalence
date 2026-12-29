import CStarAbsorption.CyclicCoefficientWeight

/-! # Exact coefficient extraction by the ambient tensor trace -/
namespace CStarAbsorption

open MulOpposite
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem ambient_trace_basis_coefficient {G : Type*} [Group G] [DecidableEq G]
    (w h g : G) (r s : ℤ) :
    coarseTrace _ (polynomialCoreTrace G)
      (polynomialRegular (h*w^r) ⊗ₜ[ℂ] op (polynomialRegular (w^s*h⁻¹*g))) =
      (if h = (w^r)⁻¹ then (1 : ℂ) else 0) *
        (if w^(s+r)*g = 1 then 1 else 0) := by
  rw [coarseTrace_tmul, polynomialCoreTrace_regular, polynomialCoreTrace_regular]
  by_cases hh : h = (w^r)⁻¹
  · subst h
    simp only [inv_mul_cancel, if_pos, inv_inv, ← zpow_add, one_mul]
  · have he : h*w^r ≠ 1 := fun h₁ => hh (eq_inv_of_mul_eq_one_left h₁)
    simp only [if_neg hh, if_neg he, zero_mul]

theorem ambientKernelTraceFunctional_diagonal_coefficient {G : Type*} [Group G] [DecidableEq G]
    (w h g : G) (r s : ℤ) :
    ambientKernelTraceFunctional g
      (polynomialRegular (w^r) ⊗ₜ[ℂ] op (polynomialRegular (w^s)))
      (diagonalPolynomialTensor G h) =
      (if h = (w^r)⁻¹ then (1 : ℂ) else 0) *
        (if w^(s+r)*g = 1 then 1 else 0) := by
  have he := ambient_trace_tensor_expansion (polynomialRegularMonoidHom G) w h g r s
  unfold diagonalPolynomialTensor ambientKernelTraceFunctional
  exact (congrArg (coarseTrace _ (polynomialCoreTrace G)) he).trans
    (ambient_trace_basis_coefficient w h g r s)

theorem ambient_trace_finite_coefficient {G : Type*} [Group G] [DecidableEq G]
    (w g : G) (r s : ℤ) (x : G →₀ ℝ) :
    ambientKernelTraceFunctional g
      (polynomialRegular (w^r) ⊗ₜ[ℂ] op (polynomialRegular (w^s)))
      (finiteDiagonalTensor G x) =
      (x ((w^r)⁻¹) : ℂ) * (if w^(s+r)*g = 1 then 1 else 0) := by
  let L := (ambientKernelTraceFunctional g
    (polynomialRegular (w^r) ⊗ₜ[ℂ] op (polynomialRegular (w^s)))).restrictScalars ℝ
  change L (finiteDiagonalTensor G x) = _
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.zero_apply, Complex.ofReal_zero, zero_mul]
  | add x y hx hy =>
    simp only [map_add, hx, hy, Finsupp.add_apply, Complex.ofReal_add, add_mul]
  | single h a =>
    have he := (congrArg L (finiteDiagonalTensor_single h a)).trans
      ((map_smul L a (diagonalPolynomialTensor G h)).trans
        (congrArg (fun c : ℂ => a • c)
          (ambientKernelTraceFunctional_diagonal_coefficient w h g r s)))
    exact he.trans (by
      by_cases hh : h = (w^r)⁻¹
      · subst h
        simp [Complex.real_smul]
      · simp [hh, Ne.symm hh])

theorem ambient_trace_cyclic_coefficient {G : Type*} [Group G] [DecidableEq G]
    (w : G) (hw : orderOf w = 0) (n r s : ℤ) (x : G →₀ ℝ) :
    ambientKernelTraceFunctional (w^n)
      (polynomialRegular (w^r) ⊗ₜ[ℂ] op (polynomialRegular (w^s)))
      (finiteDiagonalTensor G x) =
      (x (w^(-r)) : ℂ) * (if s+r+n = 0 then 1 else 0) := by
  have hc : w^(s+r)*w^n = 1 ↔ s+r+n = 0 := by
    rw [← zpow_add]
    exact infiniteOrder_zpow_eq_one w hw (s+r+n)
  exact (ambient_trace_finite_coefficient w (w^n) r s x).trans (by simp only [← zpow_neg, hc])

theorem ambient_trace_polynomial_kernel_coefficients {G : Type*} [Group G] [DecidableEq G]
    (w g : G) (x : G →₀ ℝ) (c : (ℤ × ℤ) →₀ ℂ) :
    coarseTrace _ (polynomialCoreTrace G)
      (coarseRight _ (finiteDiagonalTensor G x * polynomialTensorSynthesis w c)
        (polynomialRegular g)) =
      ∑ p ∈ c.support, c p * ((x ((w^p.1)⁻¹) : ℂ) *
        (if w^(p.2+p.1)*g = 1 then 1 else 0)) := by
  let L : CoarseTensor (reducedPolynomialCore G) →ₗ[ℂ] ℂ :=
    (coarseTrace _ (polynomialCoreTrace G)).comp
      ((LinearMap.mulLeft ℂ ((1 : reducedPolynomialCore G) ⊗ₜ[ℂ] op (polynomialRegular g))).comp
        (LinearMap.mulLeft ℂ (finiteDiagonalTensor G x)))
  change L (∑ p ∈ c.support,
    c p • (polynomialRegular (w^p.1) ⊗ₜ[ℂ] op (polynomialRegular (w^p.2)))) = _
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro p hp
  exact congrArg (fun z : ℂ => c p * z) (ambient_trace_finite_coefficient w g p.1 p.2 x)

theorem finiteCocycle_cyclic_tensor_trace {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0) (n r s : ℤ) :
    coarseTrace _ (polynomialCoreTrace (FreeGroup ι))
      ((coarseDerivationRightMul _ (finiteCocycleCoreDerivation v)
        (polynomialRegular (w^r) ⊗ₜ[ℂ] op (polynomialRegular (w^s)))).toLinearMap
          (polynomialRegular (w^n))) =
      (finiteSupportFreeCocycle v (w^n) (w^(-r)) : ℂ) * (if s+r+n = 0 then 1 else 0) := by
  let K : CoarseTensor (reducedPolynomialCore (FreeGroup ι)) :=
    polynomialRegular (w^r) ⊗ₜ[ℂ] op (polynomialRegular (w^s))
  have he := finiteCocycleCoreDerivation_kernel_regular v K (w^n)
  have hr := coarseRight_right_mul (reducedPolynomialCore (FreeGroup ι))
    (polynomialRegular (w^n)) (finiteDiagonalTensor (FreeGroup ι) (finiteSupportFreeCocycle v (w^n))) K
  exact (congrArg (coarseTrace _ (polynomialCoreTrace (FreeGroup ι)))
    (he.trans hr.symm)).trans
      (ambient_trace_cyclic_coefficient w hw n r s (finiteSupportFreeCocycle v (w^n)))

theorem finiteCocycle_power_coefficient_difference {ι : Type*}
    (v : ι → FreeGroup ι →₀ ℝ) (w h : FreeGroup ι) (n : ℤ) :
    finiteSupportFreeCocycle v (w^n) (w⁻¹*h) - finiteSupportFreeCocycle v (w^n) h =
      finiteSupportFreeCocycle v w ((w^n)⁻¹*h) - finiteSupportFreeCocycle v w h := by
  have hc : w^n*w = w*w^n := by simpa only [zpow_one] using zpow_mul_comm w n 1
  have he := (finiteSupportFreeCocycle_mul_apply v (w^n) w h).symm.trans
    ((congrArg (fun g => finiteSupportFreeCocycle v g h) hc).trans
      (finiteSupportFreeCocycle_mul_apply v w (w^n) h))
  linarith

end CStarAbsorption
