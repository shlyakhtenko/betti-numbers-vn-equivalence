import Microstates.CornerRepresentation
import Microstates.CornerMarginal

namespace Microstates.GroupPiece
open CornerRepresentation CornerMarginal
noncomputable section
variable {A G : Type} [CStarAlgebra A] [Group G] {p : A} (r : Rep (G := G) p)

def piece : Piece p where
  space := Submodule.span ℂ (Set.range r.val)
  unit := Submodule.subset_span ⟨1,r.one⟩
  mult := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨h,rfl⟩ := hy
        exact Submodule.subset_span ⟨g*h,r.mul g h⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
      | smul c _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ c a
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
    | smul c _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c a
  supp := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      exact ⟨left r g,right r g⟩
    | zero => exact ⟨mul_zero _,zero_mul _⟩
    | add _ _ _ _ a b => rw [add_mul,mul_add,a.1,a.2,b.1,b.2]; exact ⟨rfl,rfl⟩
    | smul c _ _ a => rw [smul_mul_assoc,mul_smul_comm,a.1,a.2]; exact ⟨rfl,rfl⟩

theorem project {B : Type} [CStarAlgebra B] {q : B} (s : Rep (G := G) q)
    (π : A →⋆ₐ[ℂ] B) (h : ∀ g, π (r.val g) = s.val g)
    {x} (hx : x ∈ (piece r).space) : π x ∈ (piece s).space := by
  change x ∈ Submodule.span ℂ (Set.range r.val) at hx
  change π x ∈ Submodule.span ℂ (Set.range s.val)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact Submodule.subset_span ⟨g,(h g).symm⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ c a

end
end Microstates.GroupPiece
