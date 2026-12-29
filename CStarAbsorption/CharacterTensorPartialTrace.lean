import CStarAbsorption.CharacterTensorSymmetry
import CStarAbsorption.CoarseInnerDerivation

/-! # Partial traces of evaluated character kernels -/
namespace CStarAbsorption

open MulOpposite MeasureTheory
open scoped TensorProduct

set_option maxHeartbeats 800000 in
theorem characterTensor_partialRight {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra) :
    coarsePartialRight (reducedGroupAlgebra G) (canonicalTrace G)
      (characterTensorEvaluation g q) =
      (1 / 2 : ℂ) • groupCircleCalculus g (characterMarginal q.val) := by
  let E := characterTensorLinearMap g hg
  change coarsePartialRight _ _ (E q) = _
  induction q using torusCharacterAlgebra_induction with
  | hchar n =>
    change coarsePartialRight _ _ (characterTensorEvaluation g (bundledTorusCharacter n)) = _
    rw [show characterTensorEvaluation g (bundledTorusCharacter n) =
      regularElement (g^n.1) ⊗ₜ[ℂ] op (regularElement (g^n.2)) from
        characterTensorEvaluation_character g hg n]
    rw [coarsePartialRight_tmul]
    change canonicalTrace G (regularElement (g^n.2)) • regularElement (g^n.1) = (1/2 : ℂ) • groupCircleCalculus g (characterMarginal (torusCharacter n))
    rw [canonicalTrace_infiniteOrder_character g hg, characterMarginal_character, map_smul, groupCircleCalculus_character, smul_smul]
    congr 1
    ring
  | hzero => simp [characterMarginal_zero]
  | hadd p q hp hq =>
    change coarsePartialRight _ _ (E (p+q)) =
      (1/2 : ℂ) • groupCircleCalculus g (characterMarginal (p.val+q.val))
    rw [map_add, map_add, hp, hq, characterMarginal_add, map_add, smul_add]
  | hsmul a q hq =>
    change coarsePartialRight _ _ (E (a • q)) =
      (1/2 : ℂ) • groupCircleCalculus g (characterMarginal (a • q.val))
    rw [map_smul, map_smul, hq, characterMarginal_smul, map_smul, smul_comm]

theorem characterTensor_partialRight_selfadjoint {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra)
    (hr : ∀ z, (q.val z).im = 0) :
    star (coarsePartialRight (reducedGroupAlgebra G) (canonicalTrace G)
      (characterTensorEvaluation g q)) =
    coarsePartialRight (reducedGroupAlgebra G) (canonicalTrace G)
      (characterTensorEvaluation g q) := by
  rw [characterTensor_partialRight g hg, star_smul,
    groupCircleCalculus_marginal_selfadjoint g q.val hr]
  norm_num

theorem canonicalTrace_star {G : Type*} [Group G] (a : reducedGroupAlgebra G) :
    canonicalTrace G (star a) = star (canonicalTrace G a) := by
  change Complementation.groupVectorFunctional (star a.val) =
    star (Complementation.groupVectorFunctional a.val)
  rw [← mul_one (star a.val), Complementation.groupVectorFunctional_star_mul]
  simp [Complementation.groupVectorFunctional, inner_conj_symm]

theorem characterTensor_partialLeft_neg_right {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra)
    (hr : ∀ z, (q.val z).im = 0) (ha : ∀ z, q.val z.swap = -q.val z) :
    coarsePartialLeft (reducedGroupAlgebra G) (canonicalTrace G)
      (characterTensorEvaluation g q) =
    -coarsePartialRight (reducedGroupAlgebra G) (canonicalTrace G)
      (characterTensorEvaluation g q) := by
  have h := coarsePartialLeft_dagger (reducedGroupAlgebra G)
    (canonicalTrace G) canonicalTrace_star (characterTensorEvaluation g q)
  rw [characterTensorEvaluation_skew_dagger g hg q hr ha, map_neg,
    characterTensor_partialRight_selfadjoint g hg q hr] at h
  exact neg_eq_iff_eq_neg.mp h

theorem characterTensor_partial_difference {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra)
    (hr : ∀ z, (q.val z).im = 0) (ha : ∀ z, q.val z.swap = -q.val z) :
    coarsePartialRight (reducedGroupAlgebra G) (canonicalTrace G)
      (characterTensorEvaluation g q) -
    coarsePartialLeft (reducedGroupAlgebra G) (canonicalTrace G)
      (characterTensorEvaluation g q) = groupCircleCalculus g (characterMarginal q.val) := by
  rw [characterTensor_partialLeft_neg_right g hg q hr ha, sub_neg_eq_add,
    characterTensor_partialRight g hg, ← add_smul]
  norm_num

theorem characterTensor_marginal_conjugate {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra)
    (hr : ∀ z, (q.val z).im = 0) (ha : ∀ z, q.val z.swap = -q.val z) :
    IsCoarseConjugateVariable (reducedGroupAlgebra G) (canonicalTrace G)
      (coarseInnerDerivation (reducedGroupAlgebra G) (characterTensorEvaluation g q))
      (groupCircleCalculus g (characterMarginal q.val)) := by
  rw [← characterTensor_partial_difference g hg q hr ha]
  exact coarseInnerDerivation_conjugate _ _ canonicalTrace_tracial canonicalTrace_star _
    (characterTensorEvaluation_skew_dagger g hg q hr ha)

noncomputable def reducedGroupFaithfulTrace (G : Type*) [Group G] :
    FaithfulTraceData (reducedGroupAlgebra G) where
  functional := (canonicalTrace G).toLinearMap
  star_preserving := canonicalTrace_star
  positive := canonicalTrace_square_nonneg
  faithful a := (canonicalTrace_faithful a).mp
  tracial := canonicalTrace_tracial

theorem characterTensor_marginal_adjoint_one {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra)
    (hr : ∀ z, (q.val z).im = 0) (ha : ∀ z, q.val z.swap = -q.val z) :
    ∃ hdom : coarseHilbertRealization (traceHilbertInclusion (reducedGroupFaithfulTrace G)) 1 ∈
      (traceCoarseOperator (reducedGroupFaithfulTrace G)
        (coarseInnerDerivation (reducedGroupAlgebra G) (characterTensorEvaluation g q))).adjoint.domain,
      (traceCoarseOperator (reducedGroupFaithfulTrace G)
        (coarseInnerDerivation (reducedGroupAlgebra G) (characterTensorEvaluation g q))).adjoint
        ⟨coarseHilbertRealization (traceHilbertInclusion (reducedGroupFaithfulTrace G)) 1, hdom⟩ =
      traceHilbertInclusion (reducedGroupFaithfulTrace G)
        (groupCircleCalculus g (characterMarginal q.val)) := by
  apply (adjoint_one_iff_conjugateVariable (reducedGroupFaithfulTrace G) _
    (coarseInnerDerivation_real _ _ (characterTensorEvaluation_skew_dagger g hg q hr ha)) _).mpr
  exact characterTensor_marginal_conjugate g hg q hr ha

theorem exists_character_conjugate_small_residual {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : torusCharacterAlgebra,
      (∀ z, (q.val z).im = 0) ∧ (∀ z, q.val z.swap = -q.val z) ∧
      IsCoarseConjugateVariable (reducedGroupAlgebra G) (canonicalTrace G)
        (coarseInnerDerivation (reducedGroupAlgebra G) (characterTensorEvaluation g q))
        (groupCircleCalculus g (characterMarginal q.val)) ∧
      rowColumnSize G
        ((coarseInnerDerivation (reducedGroupAlgebra G) (characterTensorEvaluation g q)).toLinearMap
          (groupCircleCalculus g (characterMarginal q.val)) - 1) < ε := by
  obtain ⟨q, hr, ha, he⟩ := exists_character_tensor_small_residual g hg ε hε
  exact ⟨q, hr, ha, characterTensor_marginal_conjugate g hg q hr ha, he⟩

-- Avoid expensive optional premise-index export for the dependent Hilbert-adjoint signature.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "characterTensor_marginal_adjoint_one"

end CStarAbsorption
