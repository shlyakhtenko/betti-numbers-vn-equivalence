import Microstates.ScalarDiagram
import Microstates.SummandFree

/-! The free complement model in Lemma 5.9 uses the same interface with
one summand of weight one. The finite group need not be abelian. -/
namespace Microstates.ScalarSeparation
open CStarAbsorption Complementation StageIdentification CanonicalTrace PairAmalgam
  TracialDiagram ThreeSteps ShuffleDiagram
open scoped ComplexOrder
noncomputable section
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

theorem singleton {A M : Type} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra M]
    (τ : FaithfulTracialState A) (P : StarSubalgebra ℂ A) (r : M →⋆ₐ[ℂ] A)
    (h : CornerWord.Free τ (fun b => if b then Set.range r else (P : Set A))) :
    CornerWord.Free τ (SummandFree.compressed P (fun _ : Unit => r.toLinearMap) ()) := by
  apply SummandFree.separate
  · intro i; change r 1 ∈ P; rw [map_one]; exact P.one_mem
  · intro i; change τ.positiveMap (r 1) ≠ 0; rw [map_one,τ.normalized]; exact one_ne_zero
  · intro i j ne; exact (ne (Subsingleton.elim _ _)).elim
  · exact fun _ => map_mul r
  · exact fun _ => map_star r
  · simp
  · have e : SummandFree.rows P (fun _ : Unit => r.toLinearMap) =
        (fun b : Bool => if b then Set.range r else (P : Set A)) := by
      funext b
      cases b <;> ext x <;> simp [SummandFree.rows]
    rwa [e]

set_option maxHeartbeats 2500000 in
theorem realize {P Q G : Type} [Group P] [Group Q] [Group G]
    (m : Diagram Unit P Q G) (hm : Realized m) :
    ∃ (l : Alg P →⋆ₐ[ℂ] Alg G) (r : Alg Q →⋆ₐ[ℂ] Alg G),
      Function.Injective l ∧ Function.Injective r ∧
      (∀ x, groupVectorFunctional (l x).val = groupVectorFunctional x.val) ∧
      (∀ x, groupVectorFunctional (r x).val = groupVectorFunctional x.val) ∧
      (∀ S : StarSubalgebra ℂ (Alg G), Set.range l ⊆ S → Set.range r ⊆ S →
        ∀ a ε, 0 < ε → ∃ y ∈ S, gap (state G) y a < ε) ∧
      CornerWord.Free (state G)
        (SummandFree.compressed l.range (fun _ : Unit => r.toLinearMap) ()) := by
  obtain ⟨θ,inj,ht,_,gen,hw⟩ := hm
  refine ⟨θ false,θ true,inj false,inj true,ht false,ht true,?_,?_⟩
  · intro S hl hr; apply gen S; intro i; cases i
    · exact hl
    · exact hr
  apply singleton
  intro i x hx
  suffices h : CenteredProduct.Word (state G)
      (base m.a m.b)
      (maps m.p m.q)
      (regular G) (fun j => Set.range (θ j)) i x by
    have z := hw i x h 1
    rw [map_one,map_one,map_one,Submonoid.coe_one,one_mul] at z
    exact z
  · have sub (j : Bool) : (if j then Set.range (θ true) else Set.range (θ false)) ⊆
        Set.range (θ j) := by cases j <;> exact Set.Subset.rfl
    induction hx with
    | single j a ha z =>
      apply CenteredProduct.Word.single j a (sub j ha)
      intro b
      rw [Subsingleton.elim b 1]; simpa only [map_one,Submonoid.coe_one,one_mul] using z
    | @cons j k w a ha z ne _ ih =>
      apply CenteredProduct.Word.cons a (sub j ha) _ ne ih
      intro b
      rw [Subsingleton.elim b 1]; simpa only [map_one,Submonoid.coe_one,one_mul] using z

theorem reference (B : Type) [Group B] [Finite B] :
    ∃ (l : Alg B →⋆ₐ[ℂ] Alg (T B)) (r : Alg (FreeGroup ℕ) →⋆ₐ[ℂ] Alg (T B)),
      Function.Injective l ∧ Function.Injective r ∧
      (∀ x, groupVectorFunctional (l x).val = groupVectorFunctional x.val) ∧
      (∀ x, groupVectorFunctional (r x).val = groupVectorFunctional x.val) ∧
      (∀ S : StarSubalgebra ℂ (Alg (T B)), Set.range l ⊆ S → Set.range r ⊆ S →
        ∀ a ε, 0 < ε → ∃ y ∈ S, gap (state (T B)) y a < ε) ∧
      CornerWord.Free (state (T B))
        (SummandFree.compressed l.range (fun _ : Unit => r.toLinearMap) ()) := by
  exact realize _ (ScalarDiagram.reference B)

end
end Microstates.ScalarSeparation
