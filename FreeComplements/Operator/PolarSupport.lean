import FreeComplements.Operator.OperatorModulus

/-!
# Exact support projections of the constructed polar factor

These identities specialize to the restriction operator in blueprint AZ03.
-/

namespace FreeComplements
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem polarOperator_inner (T : E →L[ℂ] F) (x y : E) :
    inner ℂ (polarOperator T x) (polarOperator T y) =
      inner ℂ ((operatorModulus T).range.topologicalClosure.orthogonalProjection x)
        ((operatorModulus T).range.topologicalClosure.orthogonalProjection y) :=
  (polarRangeEquiv T).inner_map_map _ _

theorem polarOperator_initial (T : E →L[ℂ] F) :
    (polarOperator T).adjoint.comp (polarOperator T) =
      (operatorModulus T).range.topologicalClosure.starProjection := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    polarOperator_inner]
  exact Submodule.inner_orthogonalProjection_eq_of_mem_left _ _

theorem polarOperator_adjoint (T : E →L[ℂ] F) :
    (polarOperator T).adjoint =
      (operatorModulus T).range.topologicalClosure.subtypeL.comp
        ((polarRangeEquiv T).symm.toLinearIsometry.toContinuousLinearMap.comp
          T.range.topologicalClosure.orthogonalProjection) := by
  have h := (polarRangeEquiv T).adjoint_eq_symm
  change (polarRangeEquiv T).toLinearIsometry.toContinuousLinearMap.adjoint =
    (polarRangeEquiv T).symm.toLinearIsometry.toContinuousLinearMap at h
  simp only [polarOperator, ContinuousLinearMap.adjoint_comp,
    Submodule.adjoint_subtypeL, Submodule.adjoint_orthogonalProjection,
    h, ContinuousLinearMap.comp_assoc]

theorem polarOperator_final (T : E →L[ℂ] F) :
    (polarOperator T).comp (polarOperator T).adjoint =
      T.range.topologicalClosure.starProjection := by
  rw [polarOperator_adjoint]
  ext y
  simp only [polarOperator, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    LinearIsometry.coe_toContinuousLinearMap,
    Submodule.orthogonalProjection_mem_subspace_eq_self,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem polarOperator_initial_ker (T : E →L[ℂ] F) :
    (polarOperator T).adjoint.comp (polarOperator T) = T.kerᗮ.starProjection := by
  simp only [polarOperator_initial, operatorModulus_range_closure]

omit [CompleteSpace E] [CompleteSpace F] in
theorem projection_restriction_ker (V : Submodule ℂ E) [CompleteSpace V]
    (Q : E →L[ℂ] F) (hQ : Set.InjOn Q V) :
    (Q.comp V.starProjection).ker = Vᗮ := by
  rw [← V.ker_starProjection]
  ext x
  change Q (V.starProjection x) = 0 ↔ V.starProjection x = 0
  constructor
  · intro hx
    exact hQ (V.starProjection_apply_mem x) V.zero_mem (hx.trans (map_zero Q).symm)
  · intro hx
    rw [hx, map_zero]

theorem polarOperator_initial_restriction (V : Submodule ℂ E) [CompleteSpace V]
    (Q : E →L[ℂ] F) (hQ : Set.InjOn Q V) :
    (polarOperator (Q.comp V.starProjection)).adjoint.comp
      (polarOperator (Q.comp V.starProjection)) = V.starProjection := by
  simp only [polarOperator_initial_ker, projection_restriction_ker V Q hQ,
    V.orthogonal_orthogonal]

theorem polarOperator_range_le (T : E →L[ℂ] F) (W : Submodule ℂ F)
    (hW : IsClosed (W : Set F)) (hT : T.range ≤ W) :
    (polarOperator T).range ≤ W := by
  rintro y ⟨x, rfl⟩
  exact T.range.topologicalClosure_minimal hT hW (polarOperator_mem_range_closure T x)

end FreeComplements
