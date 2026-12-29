import Complementation.Operator.RegularTrace
import Complementation.Operator.TraceCoefficients
import Mathlib.Topology.Algebra.StarSubalgebra

/-! # The concrete reduced group C*-algebra

This is the operator-norm closure of the left regular group algebra on ℓ²(G).
The definition is extracted from the commutator-MASA construction, without its
unneeded bounded-vector approximation machinery. Its trace is the actual identity-vector state.
-/

namespace CStarAbsorption

open Complementation

noncomputable def reducedGroupAlgebra (G : Type*) [Group G] :
    StarSubalgebra ℂ (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  (groupStarAlgebra G).topologicalClosure

instance (G : Type*) [Group G] : CompleteSpace (reducedGroupAlgebra G) :=
  inferInstanceAs (CompleteSpace (groupStarAlgebra G).topologicalClosure)

theorem reducedGroupAlgebra_isClosed (G : Type*) [Group G] :
    IsClosed (reducedGroupAlgebra G : Set (GroupHilbert G →L[ℂ] GroupHilbert G)) :=
  (groupStarAlgebra G).isClosed_topologicalClosure

theorem regular_mem_reducedGroupAlgebra {G : Type*} [Group G] (g : G) :
    leftRegularOperator g ∈ reducedGroupAlgebra G :=
  (groupStarAlgebra G).le_topologicalClosure (leftRegularOperator_mem_groupStarAlgebra g)

theorem reducedGroupAlgebra_le_vonNeumann (G : Type*) [Group G] :
    reducedGroupAlgebra G ≤ (groupVonNeumannAlgebra G).toStarSubalgebra := by
  apply StarSubalgebra.topologicalClosure_minimal (groupStarAlgebra_subset_groupVonNeumann G)
  change IsClosed (groupVonNeumannAlgebra G : Set (GroupHilbert G →L[ℂ] GroupHilbert G))
  rw [groupVonNeumannAlgebra_coe]
  exact Set.isClosed_centralizer _

noncomputable def canonicalTrace (G : Type*) [Group G] : reducedGroupAlgebra G →L[ℂ] ℂ :=
  (groupVectorFunctionalCLM G).comp (reducedGroupAlgebra G).toSubalgebra.toSubmodule.subtypeL

theorem canonicalTrace_apply {G : Type*} [Group G] (x : reducedGroupAlgebra G) :
    canonicalTrace G x = groupVectorFunctional x.val := rfl

theorem canonicalTrace_one (G : Type*) [Group G] : canonicalTrace G 1 = 1 :=
  groupVectorFunctional_one G

theorem canonicalTrace_norm_le {G : Type*} [Group G] (x : reducedGroupAlgebra G) :
    ‖canonicalTrace G x‖ ≤ ‖x‖ :=
  groupVectorFunctional_norm_le x.val

theorem canonicalTrace_square_nonneg {G : Type*} [Group G] (x : reducedGroupAlgebra G) :
    0 ≤ (canonicalTrace G (star x * x)).re :=
  groupVectorFunctional_square_nonneg x.val

theorem canonicalTrace_faithful {G : Type*} [Group G] (x : reducedGroupAlgebra G) :
    canonicalTrace G (star x * x) = 0 ↔ x = 0 := by
  simpa only [canonicalTrace_apply, ← Subtype.val_inj] using
    groupVectorFunctional_square_eq_zero_iff (reducedGroupAlgebra_le_vonNeumann G x.property)

theorem canonicalTrace_tracial {G : Type*} [Group G] (x y : reducedGroupAlgebra G) :
    canonicalTrace G (x * y) = canonicalTrace G (y * x) :=
  groupVectorFunctional_tracial (reducedGroupAlgebra_le_vonNeumann G x.property)
    (reducedGroupAlgebra_le_vonNeumann G y.property)

noncomputable def regularElement {G : Type*} [Group G] (g : G) : reducedGroupAlgebra G :=
  ⟨leftRegularOperator g, regular_mem_reducedGroupAlgebra g⟩

theorem canonicalTrace_regularElement {G : Type*} [Group G] [DecidableEq G] (g : G) :
    canonicalTrace G (regularElement g) = if g = 1 then 1 else 0 :=
  groupVectorFunctional_regular g

end CStarAbsorption
