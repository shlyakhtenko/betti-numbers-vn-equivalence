import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The concrete Hilbert space underlying the regular representation

The index type will be the free group in the application. This file constructs
the actual square-summable function space and its canonical basis; it does not
assume a group trace, von Neumann closure, or conditional expectation.
-/

namespace Complementation

noncomputable abbrev GroupHilbert (G : Type*) := lp (fun _ : G => ℂ) 2

noncomputable def groupHilbertBasis (G : Type*) : HilbertBasis G ℂ (GroupHilbert G) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

noncomputable def groupDelta {G : Type*} (g : G) : GroupHilbert G := groupHilbertBasis G g

theorem groupDelta_eq_single {G : Type*} [DecidableEq G] (g : G) :
    groupDelta g = lp.single 2 g (1 : ℂ) := by
  exact (groupHilbertBasis G).repr_self g

theorem groupDelta_orthonormal (G : Type*) : Orthonormal ℂ (groupDelta (G := G)) :=
  (groupHilbertBasis G).orthonormal

theorem groupDelta_inner {G : Type*} (g : G) (ξ : GroupHilbert G) :
    inner ℂ (groupDelta g) ξ = ξ g :=
  ((groupHilbertBasis G).repr_apply_apply ξ g).symm

theorem groupHilbert_hasSum {G : Type*} (ξ : GroupHilbert G) :
    HasSum (fun g : G => ξ g • groupDelta g) ξ :=
  (groupHilbertBasis G).hasSum_repr ξ

theorem groupDelta_dense_span (G : Type*) :
    (Submodule.span ℂ (Set.range (groupDelta (G := G)))).topologicalClosure = ⊤ :=
  (groupHilbertBasis G).dense_span

theorem groupDelta_norm {G : Type*} (g : G) : ‖groupDelta g‖ = 1 :=
  (groupDelta_orthonormal G).norm_eq_one g

theorem groupCoefficient_norm_le {G : Type*} (g : G) (ξ : GroupHilbert G) :
    ‖ξ g‖ ≤ ‖ξ‖ := by
  simpa only [groupDelta_inner, groupDelta_norm, one_mul] using
    norm_inner_le_norm (𝕜 := ℂ) (groupDelta g) ξ

theorem groupHilbert_ext {G : Type*} {ξ η : GroupHilbert G}
    (h : ∀ g, inner ℂ (groupDelta g) ξ = inner ℂ (groupDelta g) η) : ξ = η :=
  lp.ext (funext (fun g => (groupDelta_inner g ξ).symm.trans ((h g).trans (groupDelta_inner g η))))

end Complementation
