import CStarAbsorption.ReducedGroup
import CStarAbsorption.SemicircularModel
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-! # Separability of the countably generated concrete algebras -/
namespace CStarAbsorption

open TopologicalSpace Complementation

theorem countable_submonoidClosure {M : Type*} [Monoid M] {s : Set M}
    (hs : s.Countable) : (Submonoid.closure s : Set M).Countable := by
  letI : Countable s := hs.to_subtype
  letI : Countable (FreeMonoid s) := inferInstanceAs (Countable (List s))
  rw [Submonoid.closure_eq_mrange]
  exact Set.countable_range _

theorem countable_star_adjoin_closure_separable
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
    [StarModule ℂ A] [ContinuousStar A] {s : Set A} (hs : s.Countable) :
    IsSeparable ((StarAlgebra.adjoin ℂ s).topologicalClosure : Set A) := by
  have hstar : (star s).Countable := by
    rw [← Set.image_star]
    exact hs.image _
  have hp : IsSeparable (StarAlgebra.adjoin ℂ s : Set A) := by
    change IsSeparable (((StarAlgebra.adjoin ℂ s).toSubalgebra.toSubmodule) : Set A)
    rw [StarAlgebra.adjoin_toSubalgebra, Algebra.adjoin_eq_span]
    exact (countable_submonoidClosure (hs.union hstar)).isSeparable.span
  exact hp.closure

theorem reducedGroupAlgebra_separableSpace (G : Type*) [Group G] [Countable G] :
    SeparableSpace (reducedGroupAlgebra G) :=
  (countable_star_adjoin_closure_separable (Set.countable_range (leftRegularOperator (G := G)))).separableSpace
attribute [instance] reducedGroupAlgebra_separableSpace

theorem extensionAlgebra_separableSpace (G : Type*) [Group G] [Countable G] :
    SeparableSpace (extensionAlgebra G) :=
  (countable_star_adjoin_closure_separable
    ((Set.countable_range (listLeft G)).union (Set.countable_singleton (semicircularOperator G)))).separableSpace
attribute [instance] extensionAlgebra_separableSpace

theorem freeGroup_countable (α : Type*) [Countable α] : Countable (FreeGroup α) :=
  inferInstanceAs (Countable (Quot (@FreeGroup.Red.Step α)))
attribute [instance] freeGroup_countable

theorem finiteRankReducedGroup_separable (n : ℕ) :
    SeparableSpace (reducedGroupAlgebra (FreeGroup (Fin n))) := inferInstance

theorem finiteRankExtension_separable (n : ℕ) :
    SeparableSpace (extensionAlgebra (FreeGroup (Fin n))) := inferInstance

end CStarAbsorption
