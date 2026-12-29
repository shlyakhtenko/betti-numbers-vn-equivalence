import Microstates.CornerGroupClosure
import Microstates.PairedLaw

namespace Microstates.RepPiece
open CornerMarginal CornerRepresentation
noncomputable section
variable {A G : Type} [CStarAlgebra A] [Group G] {p : A} (r : Rep (G := G) p)

def piece : Piece p where
  space := Submodule.span ℂ (Set.range r.val)
  unit := Submodule.subset_span ⟨1,r.one⟩
  mult := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨g,rfl⟩ := h
      induction hy using Submodule.span_induction with
      | mem y h =>
        obtain ⟨k,rfl⟩ := h
        exact Submodule.subset_span ⟨g*k,r.mul g k⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
    | smul c a _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  supp := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨g,rfl⟩ := h
      exact ⟨left r g,right r g⟩
    | zero => exact ⟨mul_zero _,zero_mul _⟩
    | add a b _ _ ha hb => exact ⟨by rw [mul_add,ha.1,hb.1],by rw [add_mul,ha.2,hb.2]⟩
    | smul c a _ h => exact ⟨by rw [mul_smul_comm,h.1],by rw [smul_mul_assoc,h.2]⟩

theorem algebraic (D : StarSubalgebra ℂ A) {x}
    (h : x ∈ StarAlgebra.adjoin ℂ ((D : Set A) ∪ Set.range r.val)) :
    x ∈ Algebra.adjoin ℂ ((D : Set A) ∪ ((piece r).space : Set A)) := by
  apply Algebra.adjoin_mono _ h
  rintro a (ha|ha)
  · exact ha.elim Or.inl (fun e => Or.inr (Submodule.subset_span e))
  change star a ∈ (D : Set A) ∪ Set.range r.val at ha
  rcases ha with ha|⟨g,hg⟩
  · exact Or.inl (by simpa using D.star_mem' ha)
  · exact Or.inr (Submodule.subset_span ⟨g⁻¹,by rw [← r.adj,hg,star_star]⟩)

end
end Microstates.RepPiece
