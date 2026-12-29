import Complementation.Operator.GroupHilbert

/-! Hilbert coordinates containing a prescribed unit vector. -/
namespace CStarAbsorption
open Complementation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem unit_singleton_orthonormal (Ω : H) (hΩ : ‖Ω‖ = 1) :
    Orthonormal ℂ (Subtype.val : ({Ω} : Set H) → H) := by
  simpa only [orthonormal_subsingleton_iff, Set.mem_singleton_iff, Subtype.forall,
    forall_eq] using hΩ

structure PointedHilbertCoordinates (Ω : H) where
  indexSet : Set H
  point_mem : Ω ∈ indexSet
  equiv : H ≃ₗᵢ[ℂ] GroupHilbert indexSet
  map_point : equiv Ω = groupDelta ⟨Ω, point_mem⟩

noncomputable def pointedHilbertCoordinates (Ω : H) (hΩ : ‖Ω‖ = 1) :
    PointedHilbertCoordinates Ω := by
  classical
  apply Classical.choice
  obtain ⟨w, b, hw, hb⟩ := (unit_singleton_orthonormal Ω hΩ).exists_hilbertBasis_extension
  exact ⟨{
    indexSet := w
    point_mem := hw rfl
    equiv := b.repr
    map_point := (congrArg b.repr (congrFun hb ⟨Ω, hw rfl⟩)).symm.trans
      ((b.repr_self _).trans (groupDelta_eq_single _).symm) }⟩

end CStarAbsorption
