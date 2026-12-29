import Microstates.ClippedModel
import Microstates.RowOrbit

namespace Microstates.GeneratedCore
open scoped ComplexOrder
open ClippedModel TracialAction
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A →ₚ[ℂ] ℂ} {n : ℕ} {X : Fin n → A} {S : ℕ → A}

def generated (φ : A →ₚ[ℂ] ℂ) (X : Fin n → A) (S : ℕ → A) : Set A :=
  φ.gnsStarAlgHom ⁻¹' Set.centralizer (Set.centralizer
    (φ.gnsStarAlgHom '' (Set.range X ∪ Set.range S)))

theorem mem (hx : ∀ j, IsSelfAdjoint (X j)) (hs : ∀ j, IsSelfAdjoint (S j))
    {y : A} (hy : y ∈ generated φ X S) : embed φ y ∈ core φ X S := by
  let U := Set.range X ∪ Set.range S
  let B := Algebra.adjoin ℂ U
  let D := B.toSubmodule.map (embed φ)
  let T (u : U) := φ.gnsStarAlgHom u.val
  have ht (u : U) : IsSelfAdjoint (T u) := by
    have hu : IsSelfAdjoint u.val := by
      rcases u.property with ⟨i,hi⟩ | ⟨i,hi⟩
      · exact hi ▸ hx i
      · exact hi ▸ hs i
    dsimp only [T]
    rw [IsSelfAdjoint, ← map_star, hu.star_eq]
  have hinv (u : U) (z : φ.GNS) (hz : z ∈ D.topologicalClosure) :
      T u z ∈ D.topologicalClosure := by
    have hi : (D : Set φ.GNS) ⊆ T u ⁻¹' (D.topologicalClosure : Set φ.GNS) := by
      rintro _ ⟨b,hb,rfl⟩
      exact D.le_topologicalClosure ⟨u.val*b,B.mul_mem (Algebra.subset_adjoin u.property) hb,
        (left φ u.val b).symm⟩
    exact closure_minimal hi (D.isClosed_topologicalClosure.preimage (T u).continuous) hz
  have hgen : φ.gnsStarAlgHom y ∈ Set.centralizer (Set.centralizer (Set.range T)) := by
    have he : Set.range T = φ.gnsStarAlgHom '' U := Set.range_restrict _ _
    rw [he]
    exact hy
  have h1 : embed φ 1 ∈ D.topologicalClosure := D.le_topologicalClosure ⟨1,B.one_mem,rfl⟩
  have h := RowOrbit.invariant _ T ht hinv _ hgen _ h1
  rw [left,mul_one] at h
  exact h

end
end Microstates.GeneratedCore
