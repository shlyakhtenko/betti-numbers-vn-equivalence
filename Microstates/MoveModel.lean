import Microstates.AttachmentModel
import Microstates.RotateSummands

/-! Moving a free attachment within the old algebra changes neither its
weight nor the generated algebra. -/
namespace Microstates.MoveModel
open CStarAbsorption RotateSummands AttachmentModel
open scoped ComplexOrder
noncomputable section
variable {A C M I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra C] [CStarAlgebra M] (τ : FaithfulTracialState A)
    (l : C →⋆ₐ[ℂ] A) (f : I → M →ₗ[ℂ] A) (u : I → unitary A)

theorem rotate (h : FamilyExtension.Model τ l f) (hu : ∀ i, (u i).val ∈ l.range) :
    FamilyExtension.Model τ l (moved f u) where
  onto := h.onto
  mult := by
    intro i x y
    change aut u i (f i (x*y)) = aut u i (f i x)*aut u i (f i y)
    rw [h.mult,map_mul]
  adj := by
    intro i x
    change aut u i (f i (star x)) = star (aut u i (f i x))
    rw [h.adj,map_star]
  weight := fun i => by
    change τ.positiveMap (aut u i (f i 1)) ≠ 0
    rw [RotateSummands.trace]; exact h.weight i
  generate := by
    intro S hl hm
    apply h.generate S hl
    rintro i _ ⟨a,rfl⟩
    exact (RotateSummands.contains f u S (fun j => hl (hu j)) i a).mp (hm i ⟨a,rfl⟩)
  free := fun i => RotateSummands.free τ l.range f u hu i (h.free i)

def liftUnitary (v : unitary C) : unitary A :=
  ⟨l v.val,by
    constructor
    · rw [← map_star l,← map_mul l,v.property.1,map_one]
    · rw [← map_star l,← map_mul l,v.property.2,map_one]⟩

variable [PartialOrder C] [PartialOrder M] (γ : FaithfulTracialState C)
    (μ : FaithfulTracialState M) {p q : I → C} {w : I → ℂ}

theorem move (h : Realizes γ μ p w τ)
    (eq : ∀ i, ∃ v : unitary C, v.val * p i * star v.val = q i) :
    Realizes γ μ q w τ := by
  obtain ⟨a,b,hb,ha,hp,ht⟩ := h
  choose v hv using eq
  let z := fun i => liftUnitary a (v i)
  refine ⟨a,moved b z,rotate τ a b z hb (fun i => ⟨(v i).val,rfl⟩),ha,?_,?_⟩
  · intro i
    change a (q i) = a (v i).val * b i 1 * star (a (v i).val)
    rw [← hv,map_mul,map_mul,map_star,hp]
  · intro i x
    change τ.positiveMap (aut z i (b i x)) = _
    rw [RotateSummands.trace,ht]

end
end Microstates.MoveModel
