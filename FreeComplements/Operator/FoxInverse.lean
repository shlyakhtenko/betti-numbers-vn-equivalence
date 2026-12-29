import Mathlib.Analysis.InnerProductSpace.StarOrder
import FreeComplements.Operator.FoxConjugation
import CStarAbsorption.GroupCircleCalculus
import CStarAbsorption.ClosedStageState
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # The Fox Laplacian and its inverse in the reduced group C*-algebra -/
namespace FreeComplements
open Complementation CStarAbsorption
noncomputable local instance foxGroupOperatorOrder (G : Type*) :
    PartialOrder (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  ContinuousLinearMap.instLoewnerPartialOrder

noncomputable local instance foxGroupOperatorStarOrder (G : Type*) :
    StarOrderedRing (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  ContinuousLinearMap.instStarOrderedRing

/-- Every regular integer group-ring operator belongs to the concrete reduced C*-algebra. -/
theorem groupRingRegular_mem_reduced {G : Type*} [Group G] (x : MonoidAlgebra ℤ G) :
    groupRingRegular x ∈ reducedGroupAlgebra G := by
  induction x using MonoidAlgebra.induction_on with
  | hM g => simpa only [groupRingRegular_of] using regular_mem_reducedGroupAlgebra g
  | hadd x y hx hy => simpa only [map_add] using (reducedGroupAlgebra G).add_mem hx hy
  | hsmul n x hx =>
    erw [map_zsmul groupRingRegular n x]
    exact (reducedGroupAlgebra G).toSubalgebra.zsmul_mem hx n

variable {I : Type*} [DecidableEq I] [Fintype I]
/-- The actual row-adjoint product is the finite sum of coefficient squares. -/
theorem foxLaplacian_eq_sum (g : FreeGroup I) :
    foxLaplacian g = ∑ j, groupRingRegular (foxDerivative j g) *
      star (groupRingRegular (foxDerivative j g)) := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  simp only [foxLaplacian, ContinuousLinearMap.comp_apply, foxRow,
    ContinuousLinearMap.sum_apply, PiLp.proj_apply,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint]
  change (∑ j, groupRingRegular (foxDerivative j g) (((foxRow g).adjoint ξ) j)) = _
  simp only [foxRow_adjoint_apply]

/-- The actual Fox Laplacian belongs to the reduced group C*-algebra. -/
theorem foxLaplacian_mem_reduced (g : FreeGroup I) :
    foxLaplacian g ∈ reducedGroupAlgebra (FreeGroup I) := by
  rw [foxLaplacian_eq_sum]
  exact (reducedGroupAlgebra (FreeGroup I)).sum_mem fun j _ =>
    (reducedGroupAlgebra (FreeGroup I)).mul_mem (groupRingRegular_mem_reduced _)
      ((reducedGroupAlgebra (FreeGroup I)).star_mem' (groupRingRegular_mem_reduced _))

noncomputable def reducedFoxLaplacian (g : FreeGroup I) : reducedGroupAlgebra (FreeGroup I) :=
  ⟨foxLaplacian g, foxLaplacian_mem_reduced g⟩

omit [DecidableEq I] [Fintype I] in
/-- The squared Fox gap is also a lower bound in the inherited subalgebra order. -/
theorem reducedFoxLaplacian_lower {n : ℕ} {g : FreeGroup (Fin n)} (hg : RootFree g) :
    generalFoxGap g ^ 2 • (1 : reducedGroupAlgebra (FreeGroup (Fin n))) ≤
      reducedFoxLaplacian g := by
  exact freeGroup_foxLaplacian_lower hg

omit [DecidableEq I] [Fintype I] in
/-- Strict positive lower bound gives an internal C*-algebra unit. -/
theorem reducedFoxLaplacian_isUnit {n : ℕ} {g : FreeGroup (Fin n)} (hg : RootFree g) :
    IsUnit (reducedFoxLaplacian g) := by
  letI reducedClosed : IsClosed
      (reducedGroupAlgebra (FreeGroup (Fin n)) : Set
        (GroupHilbert (FreeGroup (Fin n)) →L[ℂ] GroupHilbert (FreeGroup (Fin n)))) :=
    reducedGroupAlgebra_isClosed _
  letI reducedOrder : StarOrderedRing (reducedGroupAlgebra (FreeGroup (Fin n))) :=
    closedStarSubalgebra_starOrderedRing _
  exact CStarAlgebra.isUnit_of_le _ (reducedFoxLaplacian_lower hg)
    (IsStrictlyPositive.smul (sq_pos_of_pos (freeGroup_fox_gap hg).1) isStrictlyPositive_one)

omit [DecidableEq I] [Fintype I] in
/-- Both inverse equations hold with the inverse inside the reduced C*-algebra. -/
theorem freeGroup_foxLaplacian_inverse {n : ℕ} {g : FreeGroup (Fin n)} (hg : RootFree g) :
    ∃ b : reducedGroupAlgebra (FreeGroup (Fin n)),
      foxLaplacian g * b.val = 1 ∧ b.val * foxLaplacian g = 1 := by
  obtain ⟨b, hb, hb'⟩ := isUnit_iff_exists.mp (reducedFoxLaplacian_isUnit hg)
  exact ⟨b, congrArg Subtype.val hb, congrArg Subtype.val hb'⟩

omit [DecidableEq I] [Fintype I] in
/-- Full G09: positive operator gap and a concrete internal two-sided inverse. -/
theorem freeGroup_fox_gap_and_inverse {n : ℕ} {g : FreeGroup (Fin n)} (hg : RootFree g) :
    (∃ μ : ℝ, 0 < μ ∧ μ • (1 : GroupHilbert (FreeGroup (Fin n)) →L[ℂ] _) ≤
      foxLaplacian g) ∧
    ∃ b : reducedGroupAlgebra (FreeGroup (Fin n)),
      foxLaplacian g * b.val = 1 ∧ b.val * foxLaplacian g = 1 := by
  exact ⟨⟨generalFoxGap g ^ 2, sq_pos_of_pos (freeGroup_fox_gap hg).1,
    freeGroup_foxLaplacian_lower hg⟩, freeGroup_foxLaplacian_inverse hg⟩
end FreeComplements
