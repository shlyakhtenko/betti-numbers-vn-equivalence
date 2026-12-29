import Microstates.JacobianTuple

namespace Microstates.JacobianProjection
open JacobianSecant JacobianTuple JacobianAction TracialAction
open scoped ComplexOrder
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {n m : ℕ}
    (B : StarSubalgebra ℂ A)

def space := (B.toSubalgebra.toSubmodule.map (embed φ)).topologicalClosure
instance closed : IsClosed (space φ B : Set φ.GNS) :=
  Submodule.isClosed_topologicalClosure _
instance complete : CompleteSpace (space φ B) :=
  (closed φ B).completeSpace_coe

theorem mem {x : A} (hx : x ∈ B) : embed φ x ∈ space φ B :=
  Submodule.le_topologicalClosure _ ⟨x,hx,rfl⟩

theorem stable (T : φ.GNS →L[ℂ] φ.GNS)
    (h : ∀ x ∈ B, T (embed φ x) ∈ space φ B) {v : φ.GNS} (hv : v ∈ space φ B) :
    T v ∈ space φ B := by
  apply closure_minimal (t := T ⁻¹' (space φ B : Set φ.GNS))
    _ ((closed φ B).preimage T.continuous) hv
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem commute (T : φ.GNS →L[ℂ] φ.GNS)
    (h : ∀ x ∈ B, T (embed φ x) ∈ space φ B)
    (k : ∀ x ∈ B, star T (embed φ x) ∈ space φ B) (v : φ.GNS) :
    T ((space φ B).starProjection v) = (space φ B).starProjection (T v) := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (stable φ B T h ((space φ B).starProjection_apply_mem v))
  intro y hy
  rw [← map_sub,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint]
  exact Submodule.starProjection_inner_eq_zero v _ (stable φ B _ k hy)

theorem left_comm {a : A} (ha : a ∈ B) (v : φ.GNS) :
    L φ a ((space φ B).starProjection v) = (space φ B).starProjection (L φ a v) := by
  apply commute
  · intro x hx
    rw [JacobianAction.left]
    exact mem φ B (mul_mem ha hx)
  intro x hx
  change star (φ.gnsStarAlgHom a) (embed φ x) ∈ _
  rw [← map_star,TracialAction.left]
  exact mem φ B (mul_mem (star_mem ha) hx)

theorem right_comm {a : A} (ha : a ∈ B) (v : φ.GNS) :
    R φ ht a ((space φ B).starProjection v) = (space φ B).starProjection (R φ ht a v) := by
  apply commute
  · intro x hx
    rw [JacobianAction.right]
    exact mem φ B (mul_mem hx ha)
  intro x hx
  change star (RightAction.op φ ht a) (embed φ x) ∈ _
  rw [RightAction.star_op,RightAction.op_embed]
  exact mem φ B (mul_mem hx (star_mem ha))

end
end Microstates.JacobianProjection
