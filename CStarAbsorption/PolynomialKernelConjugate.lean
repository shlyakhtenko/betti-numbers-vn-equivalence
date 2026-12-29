import CStarAbsorption.ReducedPolynomialCore
import CStarAbsorption.CoarseTensorTransport

/-! # The scalar kernel conjugate variable in the algebraic polynomial core -/
namespace CStarAbsorption

noncomputable def polynomialCoreTrace (G : Type*) [Group G] : reducedPolynomialCore G →ₗ[ℂ] ℂ :=
  (canonicalTrace G).toLinearMap.comp (reducedPolynomialCore G).subtype.toLinearMap

noncomputable def polynomialKernelMarginal {G : Type*} [Group G]
    (g : G) (q : torusCharacterAlgebra) : reducedPolynomialCore G :=
  ⟨groupCircleCalculus g (characterMarginal q.val), characterMarginal_polynomial_mem g q⟩

theorem polynomialKernel_lift_skew {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra)
    (hr : ∀ z, (q.val z).im = 0) (ha : ∀ z, q.val z.swap = -q.val z)
    (Q : CoarseTensor (reducedPolynomialCore G))
    (hQ : coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap Q =
      characterTensorEvaluation g q) : coarseDagger (reducedPolynomialCore G) Q = -Q := by
  apply coarseTensorMap_reflect_skew (reducedPolynomialCore G).subtype Subtype.val_injective
  rw [hQ]
  exact characterTensorEvaluation_skew_dagger g hg q hr ha

set_option maxHeartbeats 800000 in
theorem polynomialKernel_partial_difference {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra)
    (hr : ∀ z, (q.val z).im = 0) (ha : ∀ z, q.val z.swap = -q.val z)
    (Q : CoarseTensor (reducedPolynomialCore G))
    (hQ : coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap Q =
      characterTensorEvaluation g q) :
    coarsePartialRight (reducedPolynomialCore G) (polynomialCoreTrace G) Q -
      coarsePartialLeft (reducedPolynomialCore G) (polynomialCoreTrace G) Q =
      polynomialKernelMarginal g q := by
  apply Subtype.val_injective
  let ρ := (reducedPolynomialCore G).subtype.toLinearMap
  let τ := (canonicalTrace G).toLinearMap
  have hR := coarseTensorMap_partialRight ρ τ Q
  have hL := coarseTensorMap_partialLeft ρ τ Q
  have hdiff := congrArg₂ (fun x y : reducedGroupAlgebra G => x-y) hR hL
  have himage := congrArg (fun U => coarsePartialRight (reducedGroupAlgebra G) τ U -
    coarsePartialLeft (reducedGroupAlgebra G) τ U) hQ
  exact hdiff.trans (himage.trans (characterTensor_partial_difference g hg q hr ha))

theorem polynomialKernel_conjugate {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra)
    (hr : ∀ z, (q.val z).im = 0) (ha : ∀ z, q.val z.swap = -q.val z)
    (Q : CoarseTensor (reducedPolynomialCore G))
    (hQ : coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap Q =
      characterTensorEvaluation g q) :
    IsCoarseConjugateVariable (reducedPolynomialCore G) (polynomialCoreTrace G)
      (coarseInnerDerivation (reducedPolynomialCore G) Q) (polynomialKernelMarginal g q) := by
  rw [← polynomialKernel_partial_difference g hg q hr ha Q hQ]
  apply coarseInnerDerivation_conjugate
  · intro a b
    exact canonicalTrace_tracial a.val b.val
  · intro a
    exact canonicalTrace_star a.val
  · exact polynomialKernel_lift_skew g hg q hr ha Q hQ

theorem polynomialKernel_derivative_map {G : Type*} [Group G]
    (g : G) (q : torusCharacterAlgebra) (Q : CoarseTensor (reducedPolynomialCore G))
    (hQ : coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap Q =
      characterTensorEvaluation g q) :
    coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap
      ((coarseInnerDerivation (reducedPolynomialCore G) Q).toLinearMap
        (polynomialKernelMarginal g q)) =
      (coarseInnerDerivation (reducedGroupAlgebra G) (characterTensorEvaluation g q)).toLinearMap
        (groupCircleCalculus g (characterMarginal q.val)) := by
  rw [coarseTensorMap_innerDerivation (reducedPolynomialCore G).subtype.toAlgHom, hQ]
  rfl

set_option maxHeartbeats 800000 in
theorem exists_polynomialCore_conjugate_small_residual {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ (Q : CoarseTensor (reducedPolynomialCore G)) (p : reducedPolynomialCore G),
      coarseDagger (reducedPolynomialCore G) Q = -Q ∧
      IsCoarseConjugateVariable (reducedPolynomialCore G) (polynomialCoreTrace G)
        (coarseInnerDerivation (reducedPolynomialCore G) Q) p ∧
      rowColumnSize G
        (coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap
          ((coarseInnerDerivation (reducedPolynomialCore G) Q).toLinearMap p) - 1) < ε := by
  let q := Classical.choose (exists_character_tensor_small_residual g hg ε hε)
  have h := Classical.choose_spec (exists_character_tensor_small_residual g hg ε hε)
  have hr : ∀ z, (q.val z).im = 0 := h.1
  have ha : ∀ z, q.val z.swap = -q.val z := h.2.1
  have he := h.2.2
  let Q := Classical.choose (characterTensorEvaluation_polynomial_lift g hg q)
  have hQ := Classical.choose_spec (characterTensorEvaluation_polynomial_lift g hg q)
  refine ⟨Q, polynomialKernelMarginal g q, polynomialKernel_lift_skew g hg q hr ha Q hQ,
    polynomialKernel_conjugate g hg q hr ha Q hQ, ?_⟩
  rw [polynomialKernel_derivative_map g q Q hQ]
  exact he

-- Keep the large existence signature out of optional premise-search indexing.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "exists_polynomialCore_conjugate_small_residual"

end CStarAbsorption
