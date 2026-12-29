import FreeComplements.Operator.KernelProjection
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Concrete polar factor from Hilbert range closures

Construct the modulus by continuous functional calculus and the polar factor by
extending the norm-preserving map between the actual range closures. These are
supporting results for blueprint AZ03; equivariance is proved separately.
-/

namespace FreeComplements
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

noncomputable def operatorModulus (T : E →L[ℂ] F) : E →L[ℂ] E :=
  CFC.sqrt (T.adjoint.comp T)

theorem operatorModulus_nonneg (T : E →L[ℂ] F) : 0 ≤ operatorModulus T := CFC.sqrt_nonneg _

theorem operatorModulus_adjoint (T : E →L[ℂ] F) :
    (operatorModulus T).adjoint = operatorModulus T :=
  (IsSelfAdjoint.of_nonneg (operatorModulus_nonneg T)).star_eq

theorem operatorModulus_gram (T : E →L[ℂ] F) :
    (operatorModulus T).adjoint.comp (operatorModulus T) = T.adjoint.comp T := by
  rw [operatorModulus_adjoint]
  exact CFC.sqrt_mul_sqrt_self _
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self T))

theorem operatorModulus_norm_apply (T : E →L[ℂ] F) (x : E) :
    ‖operatorModulus T x‖ = ‖T x‖ := by
  rw [ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left,
    ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left, operatorModulus_gram]

theorem operatorModulus_ker (T : E →L[ℂ] F) :
    (operatorModulus T).ker = T.ker := by
  ext x
  change operatorModulus T x = 0 ↔ T x = 0
  rw [← norm_eq_zero, operatorModulus_norm_apply, norm_eq_zero]

theorem operatorModulus_range_closure (T : E →L[ℂ] F) :
    (operatorModulus T).range.topologicalClosure = T.kerᗮ := by
  rw [← operatorModulus_ker T, (operatorModulus T).orthogonal_ker,
    operatorModulus_adjoint]

noncomputable def rangeClosureMap (T : E →L[ℂ] F) :
    E →ₗ[ℂ] T.range.topologicalClosure :=
  T.toLinearMap.codRestrict _ (fun x =>
    T.range.le_topologicalClosure ⟨x, rfl⟩)

omit [CompleteSpace E] [CompleteSpace F] in
theorem rangeClosureMap_dense (T : E →L[ℂ] F) : DenseRange (rangeClosureMap T) := by
  exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
    Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

noncomputable def polarRangeEquiv (T : E →L[ℂ] F) :
    (operatorModulus T).range.topologicalClosure ≃ₗᵢ[ℂ] T.range.topologicalClosure :=
  (LinearEquiv.refl ℂ E).extendOfIsometry
    (rangeClosureMap (operatorModulus T)) (rangeClosureMap T)
    (rangeClosureMap_dense _) (rangeClosureMap_dense _)
    (fun x => (operatorModulus_norm_apply T x).symm)

theorem polarRangeEquiv_apply (T : E →L[ℂ] F) (x : E) :
    polarRangeEquiv T (rangeClosureMap (operatorModulus T) x) = rangeClosureMap T x :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ _

noncomputable def polarOperator (T : E →L[ℂ] F) : E →L[ℂ] F :=
  T.range.topologicalClosure.subtypeL.comp
    ((polarRangeEquiv T).toLinearIsometry.toContinuousLinearMap.comp
      (operatorModulus T).range.topologicalClosure.orthogonalProjection)

theorem polarOperator_modulus (T : E →L[ℂ] F) :
    (polarOperator T).comp (operatorModulus T) = T := by
  ext x
  change ((polarRangeEquiv T)
    ((operatorModulus T).range.topologicalClosure.orthogonalProjection
      (operatorModulus T x)) : F) = T x
  rw [show (operatorModulus T x) =
    ((rangeClosureMap (operatorModulus T) x :
      (operatorModulus T).range.topologicalClosure) : E) from rfl,
    Submodule.orthogonalProjection_mem_subspace_eq_self, polarRangeEquiv_apply]
  rfl

theorem polarOperator_norm_apply (T : E →L[ℂ] F) (x : E) :
    ‖polarOperator T x‖ =
      ‖(operatorModulus T).range.topologicalClosure.orthogonalProjection x‖ :=
  (polarRangeEquiv T).norm_map _

theorem polarOperator_norm_le (T : E →L[ℂ] F) : ‖polarOperator T‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [polarOperator_norm_apply, one_mul]
  exact Submodule.norm_orthogonalProjection_apply_le _ _

theorem polarOperator_mem_range_closure (T : E →L[ℂ] F) (x : E) :
    polarOperator T x ∈ T.range.topologicalClosure :=
  ((polarRangeEquiv T)
    ((operatorModulus T).range.topologicalClosure.orthogonalProjection x)).property

end FreeComplements
