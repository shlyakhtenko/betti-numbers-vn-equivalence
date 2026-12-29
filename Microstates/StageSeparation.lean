import Microstates.StageCorners
import Microstates.SummandFree

namespace Microstates.StageSeparation
open CornerFamily
open CStarAbsorption Complementation StageIdentification CanonicalTrace PairAmalgam
  CharacterCorner CharacterBlocks TracialDiagram ThreeSteps AbelianProduct
open scoped ComplexOrder Classical
noncomputable section
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

variable {D P H G : Type} [CommGroup D] [Fintype D] [Group P] [Group H] [Group G]
    (m : Diagram D P (D × H) G)
local notation "C" => AddChar (Additive D) ℂ

def Separated : Prop :=
  ∃ (l : Alg P →⋆ₐ[ℂ] Alg G) (r : (C → Alg H) →⋆ₐ[ℂ] Alg G),
    Function.Injective l ∧ Function.Injective r ∧
    (∀ x, groupVectorFunctional (l x).val = groupVectorFunctional x.val) ∧
    (∀ g, l (regular P g).val = (regular G (m.p g)).val) ∧
    (∀ χ, block (units m) χ ∈ Set.range l) ∧
    (∀ χ, put r χ 1 = block (units m) χ) ∧
    (∀ χ x, groupVectorFunctional (put r χ x).val =
      (Fintype.card D : ℂ)⁻¹ * groupVectorFunctional x.val) ∧
    (∀ S : StarSubalgebra ℂ (Alg G), Set.range l ⊆ S →
      (∀ χ, Set.range (put r χ) ⊆ S) →
      ∀ a ε, 0 < ε → ∃ y ∈ S, gap (state G) y a < ε) ∧
    CornerWord.Free (state G) (rows m l r) ∧
    ∀ χ, CornerWord.Free (state G) (SummandFree.compressed l.range (put r) χ)

set_option maxHeartbeats 3000000 in
theorem separate (h : Model m) : Separated m := by
  obtain ⟨l,r,il,ir,tl,gl,hp,eq,ht,gen,hf⟩ := h
  refine ⟨l,r,il,ir,tl,gl,hp,eq,ht,gen,hf,?_⟩
  apply SummandFree.separate
  · intro i; rw [eq]; exact hp i
  · intro i
    have a : (state G).positiveMap (put r i 1) =
        (Fintype.card D : ℂ)⁻¹ * (state H).positiveMap 1 := ht i 1
    rw [a,(state H).normalized,mul_one]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · intro i j ne; rw [eq,eq]; exact orthogonal _ i j ne
  · exact CharacterCorner.mul r
  · exact adjoint r
  · simp_rw [eq]; exact total _
  · have e : SummandFree.rows l.range (put r) = rows m l r := by
      funext b
      cases b
      · simp only [SummandFree.rows,rows,eq]; rfl
      · rfl
    rwa [e]

open CornerFamily StageSplit StageAttachment
attribute [local instance] StageSplit.ab StageSplit.finiteBase

theorem fresh (n : ℕ) : Separated (freshDiagram n) :=
  separate _ (StageCorners.fresh n)

theorem initial (n : ℕ) : Separated (firstDiagram n) :=
  separate _ (StageCorners.initial n)

theorem secondStage (n : ℕ) : Separated (secondDiagram n) :=
  separate _ (StageCorners.secondStage n)

end
end Microstates.StageSeparation
