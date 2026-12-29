import CStarAbsorption.CharacterTensorPartialTrace
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-! # Scalar kernel construction at every nonidentity free-group word -/
namespace CStarAbsorption

theorem freeGroup_nontrivial_infiniteOrder {ι : Type*} (w : FreeGroup ι) (hw : w ≠ 1) :
    orderOf w = 0 :=
  orderOf_eq_zero_iff.mpr (not_isOfFinOrder_of_isMulTorsionFree hw)

theorem freeGroup_exists_character_conjugate {ι : Type*} [DecidableEq ι]
    (w : FreeGroup ι) (hw : w ≠ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : torusCharacterAlgebra,
      (∀ z, (q.val z).im = 0) ∧ (∀ z, q.val z.swap = -q.val z) ∧
      IsCoarseConjugateVariable (reducedGroupAlgebra (FreeGroup ι)) (canonicalTrace (FreeGroup ι))
        (coarseInnerDerivation (reducedGroupAlgebra (FreeGroup ι)) (characterTensorEvaluation w q))
        (groupCircleCalculus w (characterMarginal q.val)) ∧
      rowColumnSize (FreeGroup ι)
        ((coarseInnerDerivation (reducedGroupAlgebra (FreeGroup ι))
          (characterTensorEvaluation w q)).toLinearMap
          (groupCircleCalculus w (characterMarginal q.val)) - 1) < ε :=
  exists_character_conjugate_small_residual w (freeGroup_nontrivial_infiniteOrder w hw) ε hε

end CStarAbsorption
