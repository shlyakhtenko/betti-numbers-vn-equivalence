import Microstates.EntryBasis
import Microstates.BundledCorner
import Mathlib.Logic.Denumerable

namespace Microstates.EntryBundle
open CStarAbsorption MatrixFrame EntryPair BundledCorner ProjectionCorner
open scoped ComplexOrder Classical
noncomputable section
variable {A C I J : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra C] [PartialOrder C] [Fintype I] [Nonempty I] [Countable J] [Infinite J]
  (γ : FaithfulTracialState C) (τ : FaithfulTracialState A)
  (l : C →⋆ₐ[ℂ] A) (p : C) (u : I → C)

theorem build (hl : ∀ x, τ.positiveMap (l x) = γ.positiveMap x)
    (fr : Frame τ l.range) (adj : star p = p) (idem : p*p = p) (ne : γ.positiveMap p ≠ 0)
    (supp : ∀ i, p*u i = u i) (same : ∀ i, u i * star (u i) = p)
    (diff : ∀ i j, i ≠ j → u i * star (u j) = 0)
    (one : ∑ i, star (u i)*u i = 1) :
    Bundled γ p (γ.positiveMap p) τ (FreeGroup J) := by
  let s : Support A := ⟨l p,by rw [← map_mul,idem],by rw [← map_star,adj],
    fun h => ne (by rw [← hl,h,map_zero])⟩
  let v := fun i => l (u i)
  have h : Units s l.range v := by
    refine ⟨fun i => ⟨_,rfl⟩,?_,?_,?_⟩
    · intro i
      exact (map_mul l p (u i)).symm.trans (congrArg l (supp i))
    · intro i
      change l (u i)*star (l (u i)) = l p
      rw [← map_star,← map_mul,same]
    · intro i j hij
      change l (u i)*star (l (u j)) = 0
      rw [← map_star,← map_mul,diff i j hij,map_zero]
  have total : ∑ i, star (v i)*v i = 1 := by
    simp only [v,← map_star,← map_mul,← map_sum,one,map_one]
  let f : ℕ ≃ ℕ × I × I := nonempty_equiv_of_countable.some
  let e : J ≃ ℕ × Unit := nonempty_equiv_of_countable.some
  obtain ⟨r,z,hf,gen⟩ := EntryBasis.build τ l.range h ⟨p,rfl⟩ total fr f
    (FreeGroup.freeGroupCongr e)
  refine ⟨l,r,hl,?_,hf,?_⟩
  · intro g
    split
    · subst g; rw [r.one]; exact hl p
    · exact z _ ‹_›
  · intro M sub hr
    apply gen M sub
    intro g
    apply hr
    intro ε he
    exact ⟨_,Submodule.subset_span ⟨g,rfl⟩,by
      change ThreeSteps.gap τ (r.val g) (r.val g) < ε
      simpa [ThreeSteps.gap] using he⟩

end
end Microstates.EntryBundle
