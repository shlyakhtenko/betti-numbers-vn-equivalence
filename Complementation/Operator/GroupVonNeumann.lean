import Complementation.Operator.GroupAlgebra
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! # The concrete double-commutant group algebra -/

namespace Complementation

noncomputable def groupVonNeumannAlgebra (G : Type*) [Group G] :
    VonNeumannAlgebra (GroupHilbert G) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ
      (groupStarAlgebra G : Set (GroupHilbert G →L[ℂ] GroupHilbert G)) :
        Set (GroupHilbert G →L[ℂ] GroupHilbert G))
  centralizer_centralizer' := by
    simp

theorem groupVonNeumannAlgebra_coe (G : Type*) [Group G] :
    (groupVonNeumannAlgebra G : Set (GroupHilbert G →L[ℂ] GroupHilbert G)) =
      Set.centralizer (Set.centralizer
        (groupStarAlgebra G : Set (GroupHilbert G →L[ℂ] GroupHilbert G))) := by
  simpa only [StarMemClass.star_coe_eq, Set.union_self] using
    (StarSubalgebra.coe_centralizer_centralizer ℂ
      (groupStarAlgebra G : Set (GroupHilbert G →L[ℂ] GroupHilbert G)))

theorem groupStarAlgebra_subset_groupVonNeumann (G : Type*) [Group G] :
    (groupStarAlgebra G : Set (GroupHilbert G →L[ℂ] GroupHilbert G)) ⊆
      groupVonNeumannAlgebra G := by
  rw [groupVonNeumannAlgebra_coe]
  exact Set.subset_centralizer_centralizer

theorem leftRegularOperator_mem_groupVonNeumann {G : Type*} [Group G] (g : G) :
    leftRegularOperator g ∈ groupVonNeumannAlgebra G :=
  groupStarAlgebra_subset_groupVonNeumann G (leftRegularOperator_mem_groupStarAlgebra g)

end Complementation
