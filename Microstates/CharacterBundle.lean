import Microstates.EntryBundle
import Microstates.StageComplement

namespace Microstates.CharacterBundle
open CStarAbsorption Complementation StageIdentification CanonicalTrace FreeICC
  BundledCorner StageComplement BasisTransport CharacterBlocks
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

variable {A I : Type} [CStarAlgebra A] [Fintype I]

theorem rows (p : I → A) (k : I) (adj : ∀ i, star (p i) = p i)
    (idem : ∀ i, p i*p i = p i) (orth : ∀ i j, i ≠ j → p i*p j = 0)
    (one : ∑ i, p i = 1) (v : I → unitary A)
    (eq : ∀ i, (v i).val*p i*star (v i).val = p k) :
    ∃ u : I → A, (∀ i, p k*u i = u i) ∧ (∀ i, u i*star (u i) = p k) ∧
      (∀ i j, i ≠ j → u i*star (u j) = 0) ∧ ∑ i, star (u i)*u i = 1 := by
  let u := fun i => (v i).val*p i
  refine ⟨u,?_,?_,?_,?_⟩
  · intro i
    unfold u
    rw [← eq i,← mul_assoc,mul_assoc _ (star (v i).val),(v i).property.1,
      mul_one,mul_assoc,idem]
  · intro i
    unfold u
    rw [star_mul,adj,← mul_assoc,mul_assoc (v i).val (p i) (p i),idem,eq]
  · intro i j ne
    unfold u
    rw [star_mul,adj,← mul_assoc,mul_assoc _ (p i),orth i j ne,mul_zero,zero_mul]
  · rw [← one]
    apply Finset.sum_congr rfl
    intro i _
    unfold u
    rw [star_mul,adj,← mul_assoc,mul_assoc _ (star (v i).val),(v i).property.1,mul_one,idem]

set_option maxHeartbeats 2200000 in
theorem realize {G D J : Type} [Group G] [AddCommGroup D] [Fintype D]
    [Countable J] [Infinite J] (icc : ∀ x : G, x ≠ 1 → (conjugates x).Infinite)
    (h : HasFrame G) (w : Multiplicative D →* unitary (Alg G))
    (zero : ∀ d : D, d ≠ 0 → (state G).positiveMap (w (Multiplicative.ofAdd d)).val = 0)
    (k : AddChar D ℂ) :
    Bundled (state G) (block w k) (Fintype.card D : ℂ)⁻¹ (state F) (FreeGroup J) := by
  obtain ⟨l,hl,fr⟩ := h
  have wt (i : AddChar D ℂ) : (state G).positiveMap (block w i) = (Fintype.card D : ℂ)⁻¹ :=
    weight w (state G).positiveMap.toLinearMap (state G).normalized zero i
  have conjugate (i : AddChar D ℂ) :=
    ProjectionConjugacy.conjugate icc (adj w i) (idem w i) (adj w k) (idem w k)
      ((wt i).trans (wt k).symm)
  choose v eq using conjugate
  obtain ⟨u,supp,same,diff,one⟩ := rows (block w) k (adj w) (idem w)
    (orthogonal w) (total w) v eq
  have ne : (state G).positiveMap (block w k) ≠ 0 := by
    rw [wt]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [← wt k]
  exact EntryBundle.build (state G) (state F) l (block w k) u hl fr
    (adj w k) (idem w k) ne supp same diff one

end
end Microstates.CharacterBundle
