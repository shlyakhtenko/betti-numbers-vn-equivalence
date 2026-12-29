import Complementation.Operator.GroupVonNeumann

/-! # Right translations commute with the concrete double commutant -/

namespace Complementation

theorem rightRegularOperator_mem_groupStarCentralizer {G : Type*} [Group G] (g : G) :
    rightRegularOperator g ∈ Set.centralizer
      (groupStarAlgebra G : Set (GroupHilbert G →L[ℂ] GroupHilbert G)) := by
  intro x hx
  exact ((StarSubalgebra.mem_centralizer_iff (R := ℂ)).mp
    (groupStarAlgebra_le_rightCentralizer G hx) _ (Set.mem_range_self g)).1.symm

theorem groupVonNeumann_commutes_right {G : Type*} [Group G]
    {x : GroupHilbert G →L[ℂ] GroupHilbert G} (hx : x ∈ groupVonNeumannAlgebra G) (g : G) :
    x * rightRegularOperator g = rightRegularOperator g * x := by
  have hx' : x ∈ Set.centralizer (Set.centralizer
      (groupStarAlgebra G : Set (GroupHilbert G →L[ℂ] GroupHilbert G))) :=
    (groupVonNeumannAlgebra_coe G) ▸ hx
  exact (hx' _ (rightRegularOperator_mem_groupStarCentralizer g)).symm

theorem groupVonNeumann_apply_delta {G : Type*} [Group G]
    {x : GroupHilbert G →L[ℂ] GroupHilbert G} (hx : x ∈ groupVonNeumannAlgebra G) (g : G) :
    x (groupDelta g) = rightRegular g⁻¹ (x (groupDelta (1 : G))) := by
  simpa only [rightRegular_delta, inv_inv, one_mul] using
    (show x (rightRegular g⁻¹ (groupDelta (1 : G))) =
        rightRegular g⁻¹ (x (groupDelta (1 : G))) from
      DFunLike.congr_fun (groupVonNeumann_commutes_right hx g⁻¹) (groupDelta (1 : G)))

theorem groupVonNeumann_ext {G : Type*} [Group G]
    {x y : GroupHilbert G →L[ℂ] GroupHilbert G}
    (hx : x ∈ groupVonNeumannAlgebra G) (hy : y ∈ groupVonNeumannAlgebra G)
    (h : x (groupDelta (1 : G)) = y (groupDelta (1 : G))) : x = y := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (groupDelta_dense_span G))
  rintro _ ⟨g, rfl⟩
  rw [groupVonNeumann_apply_delta hx, groupVonNeumann_apply_delta hy, h]

theorem groupVonNeumann_vector_injective (G : Type*) [Group G] :
    Function.Injective (fun x : groupVonNeumannAlgebra G =>
      (x : GroupHilbert G →L[ℂ] GroupHilbert G) (groupDelta (1 : G))) :=
  fun x y h => Subtype.ext (groupVonNeumann_ext x.property y.property h)

end Complementation
