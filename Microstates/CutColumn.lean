import Microstates.MatrixTrace

namespace Microstates.CutColumn
open Complementation Blocks MatrixTrace
noncomputable section
variable {G F : Type*} [Group G] [Fintype F]
local notation "H" => PiLp 2 (fun _ : F => GroupHilbert G)

def atOne : (groupVonNeumannAlgebra G).toStarSubalgebra →ₗ[ℂ] GroupHilbert G where
  toFun a := a.val (groupDelta (1 : G))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def unit (g : G) : (groupVonNeumannAlgebra G).toStarSubalgebra := ⟨leftRegularOperator g, leftRegularOperator_mem_groupVonNeumann g⟩

theorem at_unit (g : G) : atOne (unit g) = groupDelta g := by
  change leftRegular g (groupDelta (1 : G)) = _
  rw [leftRegular_delta, mul_one]

theorem dense : DenseRange (atOne (G := G)) := by
  apply Dense.mono _ (Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (groupDelta_dense_span G))
  change Submodule.span ℂ (Set.range (groupDelta (G := G))) ≤ LinearMap.range (atOne (G := G))
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact ⟨unit g,at_unit g⟩

def J : (F → (groupVonNeumannAlgebra G).toStarSubalgebra) →ₗ[ℂ] H where
  toFun x := WithLp.toLp 2 fun i => atOne (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype F] in
theorem denseJ : DenseRange (J (F := F) (G := G)) := by
  have d := DenseRange.piMap (f := fun _ : F => atOne (G := G)) (fun _ => dense)
  exact (Function.Surjective.denseRange (WithLp.toLp_surjective (V := F → GroupHilbert G) 2)).comp d (PiLp.continuous_toLp 2 (fun _ : F => GroupHilbert G))

def entries {P : H →L[ℂ] H} (m : InAlgebra P) : Matrix F F (groupVonNeumannAlgebra G).toStarSubalgebra :=
  Matrix.of fun i j => ⟨block P i j,m i j⟩

theorem act {P : H →L[ℂ] H} (m : InAlgebra P) (x : F → (groupVonNeumannAlgebra G).toStarSubalgebra) :
    J ((entries m).mulVec x) = P (J x) := by
  apply PiLp.ext
  intro i
  rw [apply_eq_sum]
  change atOne (∑ j, entries m i j * x j) = _
  rw [map_sum]
  rfl

theorem norm (x : F → (groupVonNeumannAlgebra G).toStarSubalgebra) :
    ‖J x‖ ^ 2 = ∑ i, (groupVectorFunctional ((x i).val * star (x i).val)).re := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [groupVectorFunctional_tracial (y := star (x i).val) (x i).property (star (x i)).property,
    groupVectorFunctional_square_re]
  rfl

end
end Microstates.CutColumn
