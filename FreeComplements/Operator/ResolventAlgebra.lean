import FreeComplements.Operator.ResolventBounds

/-! # Concrete reduced-group-algebra membership for the Fox resolvent -/

namespace FreeComplements
open Complementation CStarAbsorption
variable {n : ℕ} {g : FreeGroup (Fin n)}

theorem foxKernelCoordinate_formula (hg : RootFree g) (j : Fin n) :
    projectionCompression (foxKernelProjection hg) (coordinateEmbedding j) =
      1 - (groupRingRegular (foxDerivative j g)).adjoint * (foxInverse hg).val *
        groupRingRegular (foxDerivative j g) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [coordinateCompression_apply, foxKernelProjection_eq]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.comp_apply, foxRightInverse, PiLp.sub_apply, PiLp.single_apply,
    ite_true, foxRow_single, foxRow_adjoint_apply,
    ContinuousLinearMap.mul_apply]

theorem foxKernelCoordinate_mem_reduced (hg : RootFree g) (j : Fin n) :
    projectionCompression (foxKernelProjection hg) (coordinateEmbedding j) ∈
      reducedGroupAlgebra (FreeGroup (Fin n)) := by
  rw [foxKernelCoordinate_formula]
  exact (reducedGroupAlgebra _).sub_mem (reducedGroupAlgebra _).one_mem
    ((reducedGroupAlgebra _).mul_mem
      ((reducedGroupAlgebra _).mul_mem
        ((reducedGroupAlgebra _).star_mem' (groupRingRegular_mem_reduced _))
        (foxInverse hg).property) (groupRingRegular_mem_reduced _))

theorem amplifyingOperator_mem_reduced {G : Type*} [Group G] (a h : G) (m : ℕ) :
    amplifyingOperator a h m ∈ reducedGroupAlgebra G := by
  exact (reducedGroupAlgebra G).sum_mem fun l _ =>
    regular_mem_reducedGroupAlgebra (amplifyingPrefix a h m l)

theorem foxAmplifyingGram_mem_reduced (hg : RootFree g) (j : Fin n) (m : ℕ) :
    (foxAmplifyingRow hg j m).comp (foxAmplifyingRow hg j m).adjoint ∈
      reducedGroupAlgebra (FreeGroup (Fin n)) := by
  rw [foxAmplifyingRow_gram]
  exact (reducedGroupAlgebra _).mul_mem (amplifyingOperator_mem_reduced _ _ _)
    ((reducedGroupAlgebra _).mul_mem (foxKernelCoordinate_mem_reduced hg j)
      ((reducedGroupAlgebra _).star_mem' (amplifyingOperator_mem_reduced _ _ _)))

theorem foxResolvent_mem_reduced (hg : RootFree g) (j : Fin n) (m : ℕ) :
    rectangularResolvent (foxAmplifyingRow hg j m) ∈
      reducedGroupAlgebra (FreeGroup (Fin n)) :=
  rectangularResolvent_mem _ _ (reducedGroupAlgebra_isClosed _)
    (foxAmplifyingGram_mem_reduced hg j m)

end FreeComplements
