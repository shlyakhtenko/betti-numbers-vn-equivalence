import Complementation.Operator.RegularAdjoint
import Mathlib.Algebra.Star.Subalgebra

/-! # The concrete group-generated star algebra -/

namespace Complementation

noncomputable def groupStarAlgebra (G : Type*) [Group G] :
    StarSubalgebra ℂ (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  StarAlgebra.adjoin ℂ (Set.range (leftRegularOperator (G := G)))

theorem leftRegularOperator_mem_groupStarAlgebra {G : Type*} [Group G] (g : G) :
    leftRegularOperator g ∈ groupStarAlgebra G :=
  StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self g)

theorem leftRegularOperator_mem_rightCentralizer {G : Type*} [Group G] (g : G) :
    leftRegularOperator g ∈
      StarSubalgebra.centralizer ℂ (Set.range (rightRegularOperator (G := G))) := by
  apply (StarSubalgebra.mem_centralizer_iff (R := ℂ)).mpr
  rintro _ ⟨h, rfl⟩
  exact ⟨(regularOperator_commute g h).symm, by
    simpa only [ContinuousLinearMap.star_eq_adjoint, rightRegularOperator_adjoint] using
      (regularOperator_commute g h⁻¹).symm⟩

theorem groupStarAlgebra_le_rightCentralizer (G : Type*) [Group G] :
    groupStarAlgebra G ≤
      StarSubalgebra.centralizer ℂ (Set.range (rightRegularOperator (G := G))) :=
  StarAlgebra.adjoin_le (by
    rintro _ ⟨g, rfl⟩
    exact leftRegularOperator_mem_rightCentralizer g)

end Complementation
