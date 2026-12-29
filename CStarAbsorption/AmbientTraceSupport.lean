import CStarAbsorption.LaurentAmbientKernel
import CStarAbsorption.PolynomialKernelConjugate

/-! # Cyclic support of the ambient tensor trace -/
namespace CStarAbsorption

open MulOpposite
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem ambient_trace_indices_force_power {G : Type*} [Group G]
    (w h g : G) (r s : ℤ) (hh : h*w^r = 1) (hg : w^s*h⁻¹*g = 1) :
    g = w^(-(s+r)) := by
  have he : h = (w^r)⁻¹ := eq_inv_of_mul_eq_one_left hh
  rw [he, inv_inv, ← zpow_add] at hg
  exact (eq_inv_of_mul_eq_one_right hg).trans (zpow_neg w (s+r)).symm

theorem polynomialCoreTrace_regular {G : Type*} [Group G] [DecidableEq G] (g : G) :
    polynomialCoreTrace G (polynomialRegular g) = if g = 1 then 1 else 0 :=
  canonicalTrace_regularElement g

theorem ambient_trace_basis_off_cyclic {G : Type*} [Group G] [DecidableEq G]
    (w h g : G) (r s : ℤ) (hg : g ∉ Subgroup.zpowers w) :
    coarseTrace _ (polynomialCoreTrace G)
      (polynomialRegular (h*w^r) ⊗ₜ[ℂ] op (polynomialRegular (w^s*h⁻¹*g))) = 0 := by
  rw [coarseTrace_tmul, polynomialCoreTrace_regular, polynomialCoreTrace_regular]
  split_ifs with h₁ h₂
  · exact False.elim (hg (Subgroup.mem_zpowers_iff.mpr
      ⟨-(s+r), (ambient_trace_indices_force_power w h g r s h₁ h₂).symm⟩))
  all_goals simp

theorem ambient_trace_tensor_expansion {A G : Type*} [Ring A] [Algebra ℂ A] [Group G]
    (ρ : G →* A) (w h g : G) (r s : ℤ) :
    coarseRight A ((ρ h ⊗ₜ[ℂ] op (ρ h⁻¹)) * (ρ (w^r) ⊗ₜ[ℂ] op (ρ (w^s)))) (ρ g) =
      ρ (h*w^r) ⊗ₜ[ℂ] op (ρ (w^s*h⁻¹*g)) := by
  simp only [coarseTensor_mul, coarseRight_tmul, ← map_mul]

noncomputable def ambientKernelTraceFunctional {G : Type*} [Group G]
    (g : G) (K : CoarseTensor (reducedPolynomialCore G)) :
    CoarseTensor (reducedPolynomialCore G) →ₗ[ℂ] ℂ :=
  (coarseTrace _ (polynomialCoreTrace G)).comp
    ((LinearMap.mulLeft ℂ ((1 : reducedPolynomialCore G) ⊗ₜ[ℂ] op (polynomialRegular g))).comp
      (LinearMap.mulRight ℂ K))

theorem ambientKernelTraceFunctional_diagonal {G : Type*} [Group G] [DecidableEq G]
    (w h g : G) (r s : ℤ) (hg : g ∉ Subgroup.zpowers w) :
    ambientKernelTraceFunctional g
      (polynomialRegular (w^r) ⊗ₜ[ℂ] op (polynomialRegular (w^s)))
      (diagonalPolynomialTensor G h) = 0 := by
  have he := ambient_trace_tensor_expansion (polynomialRegularMonoidHom G) w h g r s
  unfold diagonalPolynomialTensor ambientKernelTraceFunctional
  exact (congrArg (coarseTrace _ (polynomialCoreTrace G)) he).trans
    (ambient_trace_basis_off_cyclic w h g r s hg)

theorem ambientKernelTraceFunctional_finiteDiagonal {G : Type*} [Group G] [DecidableEq G]
    (w g : G) (r s : ℤ) (hg : g ∉ Subgroup.zpowers w) (x : G →₀ ℝ) :
    ambientKernelTraceFunctional g
      (polynomialRegular (w^r) ⊗ₜ[ℂ] op (polynomialRegular (w^s)))
      (finiteDiagonalTensor G x) = 0 := by
  let L := (ambientKernelTraceFunctional g
    (polynomialRegular (w^r) ⊗ₜ[ℂ] op (polynomialRegular (w^s)))).restrictScalars ℝ
  change L (finiteDiagonalTensor G x) = 0
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single h a =>
    exact (congrArg L (finiteDiagonalTensor_single h a)).trans
      ((map_smul L a (diagonalPolynomialTensor G h)).trans
        ((congrArg (fun c : ℂ => a • c)
          (ambientKernelTraceFunctional_diagonal w h g r s hg)).trans (smul_zero a)))

theorem ambient_trace_polynomial_kernel_off_cyclic {G : Type*} [Group G] [DecidableEq G]
    (w g : G) (hg : g ∉ Subgroup.zpowers w) (x : G →₀ ℝ) (c : (ℤ × ℤ) →₀ ℂ) :
    coarseTrace _ (polynomialCoreTrace G)
      (coarseRight _ (finiteDiagonalTensor G x * polynomialTensorSynthesis w c)
        (polynomialRegular g)) = 0 := by
  let L : CoarseTensor (reducedPolynomialCore G) →ₗ[ℂ] ℂ :=
    (coarseTrace _ (polynomialCoreTrace G)).comp
      ((LinearMap.mulLeft ℂ ((1 : reducedPolynomialCore G) ⊗ₜ[ℂ] op (polynomialRegular g))).comp
        (LinearMap.mulLeft ℂ (finiteDiagonalTensor G x)))
  change L (polynomialTensorSynthesis w c) = 0
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c d hc hd => simp only [map_add, hc, hd, add_zero]
  | single n a =>
    have hs : polynomialTensorSynthesis w (Finsupp.single n a) =
        a • (polynomialRegular (w^n.1) ⊗ₜ[ℂ] op (polynomialRegular (w^n.2))) :=
      Finsupp.linearCombination_single ℂ a n
    exact (congrArg L hs).trans
      ((map_smul L a _).trans
        ((congrArg (fun z : ℂ => a • z)
          (ambientKernelTraceFunctional_finiteDiagonal w g n.1 n.2 hg x)).trans (smul_zero a)))

theorem finiteCocycle_polynomial_kernel_trace_off_cyclic {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w g : FreeGroup ι) (hg : g ∉ Subgroup.zpowers w)
    (c : (ℤ × ℤ) →₀ ℂ) :
    coarseTrace _ (polynomialCoreTrace (FreeGroup ι))
      ((coarseDerivationRightMul _ (finiteCocycleCoreDerivation v)
        (polynomialTensorSynthesis w c)).toLinearMap (polynomialRegular g)) = 0 := by
  have he := finiteCocycleCoreDerivation_kernel_regular v (polynomialTensorSynthesis w c) g
  have hr := coarseRight_right_mul (reducedPolynomialCore (FreeGroup ι))
    (polynomialRegular g) (finiteDiagonalTensor (FreeGroup ι) (finiteSupportFreeCocycle v g))
    (polynomialTensorSynthesis w c)
  exact (congrArg (coarseTrace _ (polynomialCoreTrace (FreeGroup ι)))
    (he.trans hr.symm)).trans
      (ambient_trace_polynomial_kernel_off_cyclic w g hg (finiteSupportFreeCocycle v g) c)

theorem polynomial_kernel_lift_eq_synthesis {G : Type*} [Group G] [DecidableEq G]
    (w : G) (hw : orderOf w = 0) (q : torusCharacterAlgebra)
    (K : CoarseTensor (reducedPolynomialCore G))
    (hK : coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap K =
      characterTensorEvaluation w q) :
    ∃ c : (ℤ × ℤ) →₀ ℂ, K = polynomialTensorSynthesis w c := by
  obtain ⟨c, hc⟩ := characterSynthesis_surjective_on_algebra q
  refine ⟨c, ?_⟩
  apply coarseTensorMap_injective (reducedPolynomialCore G).subtype.toLinearMap
    Subtype.val_injective
  exact hK.trans ((characterTensorEvaluation_eq w hw q c hc).trans
    (polynomialTensorSynthesis_map w c).symm)

theorem finiteCocycle_lifted_kernel_trace_off_cyclic {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w g : FreeGroup ι) (hw : orderOf w = 0)
    (hg : g ∉ Subgroup.zpowers w) (q : torusCharacterAlgebra)
    (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι)))
    (hK : coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap K =
      characterTensorEvaluation w q) :
    coarseTrace _ (polynomialCoreTrace (FreeGroup ι))
      ((coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) K).toLinearMap
        (polynomialRegular g)) = 0 := by
  let h := polynomial_kernel_lift_eq_synthesis w hw q K hK
  let c := Classical.choose h
  have hc := Classical.choose_spec h
  exact (congrArg (fun T : CoarseTensor (reducedPolynomialCore (FreeGroup ι)) =>
    coarseTrace _ (polynomialCoreTrace (FreeGroup ι))
      ((coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) T).toLinearMap
        (polynomialRegular g))) hc).trans
    (finiteCocycle_polynomial_kernel_trace_off_cyclic v w g hg c)

end CStarAbsorption
