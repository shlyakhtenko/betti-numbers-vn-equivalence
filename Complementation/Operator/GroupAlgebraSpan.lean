import Complementation.Operator.GroupAlgebra

/-! # The algebraic group algebra is the linear span of regular elements -/

namespace Complementation

theorem regular_closure_subset_range {G : Type*} [Group G] :
    (Submonoid.closure (Set.range (leftRegularOperator (G := G)) ∪
      star (Set.range (leftRegularOperator (G := G)))) : Set _) ⊆
        Set.range (leftRegularOperator (G := G)) := by
  intro x hx
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact hx
    · change star x ∈ Set.range (leftRegularOperator (G := G)) at hx
      obtain ⟨g, hg⟩ := hx
      refine ⟨g⁻¹, ?_⟩
      simpa only [ContinuousLinearMap.star_eq_adjoint, leftRegularOperator_adjoint,
        ContinuousLinearMap.adjoint_adjoint] using congrArg star hg
  | one => exact ⟨1, leftRegularOperator_one⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨g, rfl⟩ := ihx
    obtain ⟨h, rfl⟩ := ihy
    exact ⟨g * h, leftRegularOperator_mul g h⟩

theorem groupStarAlgebra_eq_span (G : Type*) [Group G] :
    (groupStarAlgebra G).toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range (leftRegularOperator (G := G))) := by
  apply le_antisymm
  · rw [groupStarAlgebra, StarAlgebra.adjoin_eq_span]
    exact Submodule.span_mono regular_closure_subset_range
  · exact Submodule.span_le.mpr (by
      rintro x ⟨g, rfl⟩
      exact leftRegularOperator_mem_groupStarAlgebra g)

end Complementation
