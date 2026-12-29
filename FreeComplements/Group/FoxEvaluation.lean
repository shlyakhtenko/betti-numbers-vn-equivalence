import FreeComplements.Group.Fox
import FreeComplements.Group.RegularCocycle
import Complementation.Operator.RegularAdjoint
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Analysis.Normed.Lp.PiLp

namespace FreeComplements
open Complementation
variable {G : Type*} [Group G]

noncomputable def regularOperatorHom : G →* (GroupHilbert G →L[ℂ] GroupHilbert G) where
  toFun := leftRegularOperator
  map_one' := leftRegularOperator_one
  map_mul' := leftRegularOperator_mul

noncomputable def groupRingRegular :
    MonoidAlgebra ℤ G →+* (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom _) regularOperatorHom
    (fun n a => Int.cast_commute n (regularOperatorHom a))

theorem groupRingRegular_of (g : G) :
    groupRingRegular (MonoidAlgebra.of ℤ G g) = leftRegularOperator g := by
  simp [groupRingRegular, MonoidAlgebra.of, regularOperatorHom]

variable {I : Type*} [DecidableEq I] [Fintype I]
noncomputable def foxEvaluation (k : I → GroupHilbert (FreeGroup I)) (g : FreeGroup I) :
    GroupHilbert (FreeGroup I) := ∑ j, groupRingRegular (foxDerivative j g) (k j)

theorem foxEvaluation_isCocycle (k : I → GroupHilbert (FreeGroup I)) :
    IsRegularCocycle (foxEvaluation k) := by
  intro g h
  simp only [foxEvaluation, foxDerivative_mul, map_add, map_mul, groupRingRegular_of,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply, Finset.sum_add_distrib]
  simp only [← map_sum]
  rfl

theorem foxEvaluation_of (k : I → GroupHilbert (FreeGroup I)) (i : I) :
    foxEvaluation k (FreeGroup.of i) = k i := by
  unfold foxEvaluation
  rw [Finset.sum_eq_single i]
  · simp [foxDerivative_of]
  · intro b _ hb
    simp [foxDerivative_of, Ne.symm hb]
  · simp

theorem foxEvaluation_eq_regularCocycle (k : I → GroupHilbert (FreeGroup I))
    (g : FreeGroup I) : foxEvaluation k g = regularCocycle k g :=
  regularCocycle_unique k (foxEvaluation_isCocycle k) (foxEvaluation_of k) g

noncomputable def foxRow (g : FreeGroup I) :
    PiLp 2 (fun _ : I => GroupHilbert (FreeGroup I)) →L[ℂ] GroupHilbert (FreeGroup I) :=
  ∑ j, (groupRingRegular (foxDerivative j g)).comp (PiLp.proj 2 _ j)

theorem foxRow_apply (g : FreeGroup I)
    (k : PiLp 2 (fun _ : I => GroupHilbert (FreeGroup I))) :
    foxRow g k = regularCocycle (fun i => k i) g := by
  rw [← foxEvaluation_eq_regularCocycle]
  simp [foxRow, foxEvaluation, ContinuousLinearMap.sum_apply]

end FreeComplements
