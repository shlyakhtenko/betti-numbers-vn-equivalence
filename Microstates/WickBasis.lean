import Microstates.WickJoint

/-! Pass from a countable semicircular complement to a generating free group. -/
namespace Microstates.WickBasis
open CStarAbsorption FreeConjugation WickChain WickSpan WickHaar WickCalculus
  FreeBasis CombinedRepresentation JointCornerWord MomentClosure CornerRepresentation
open scoped ComplexOrder
noncomputable section
variable {A C : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    [CStarAlgebra C] (τ : FaithfulTracialState A) (l : C →⋆ₐ[ℂ] A)
    (s : ℕ → A) (sa : ∀ n, IsSelfAdjoint (s n))
    (hw : ∀ n, Standard τ.positiveMap.toLinearMap (s n))

def cyclic (n : ℕ) : FreeGroup Unit →* unitary A :=
  (characters (circle (sa n) (WickNorm.bound τ (sa n) (hw n)))).comp
    FreeGroup.mulEquivIntOfUnique.toMonoidHom

def row (n : ℕ) : Rep (G := FreeGroup Unit) (1 : A) := rep (cyclic τ s sa hw n)

def family (i : Option ℕ) : Set A := close τ (WickSpan.sides l.range s i)

theorem centered (n : ℕ) (g : FreeGroup Unit) (ne : g ≠ 1) :
    (row τ s sa hw n).val g ∈ family τ l s (some n) ∧
      τ.positiveMap ((row τ s sa hw n).val g) = 0 := by
  constructor
  · apply WickJoint.normClose
    exact WickGeneration.inside (sa n) (WickNorm.bound τ (sa n) (hw n))
      (WickSpan.sides l.range s (some n))
      (StarAlgebra.subset_adjoin ℂ {s n} (Set.mem_singleton _))
      ((fourier ((FreeGroup.mulEquivIntOfUnique g).toAdd) : C(UnitAddCircle, ℂ)).comp
        ⟨fun z => SemicirclePhase.phase z.val,
          SemicirclePhase.continuous_phase.comp continuous_subtype_val⟩)
  · apply WickHaar.haar τ (sa n) (hw n) (FreeGroup.mulEquivIntOfUnique g)
    exact fun e => ne (FreeGroup.mulEquivIntOfUnique.injective (e.trans (map_one _).symm))

theorem contains (M : StarSubalgebra ℂ A)
    (hm : ∀ g, (lift (row τ s sa hw) g).val ∈ M) (n : ℕ) :
    s n ∈ BoundedClosure.algebra τ M := by
  apply WickGeneration.generates τ (sa n) (WickNorm.bound τ (sa n) (hw n)) (hw n) M
  intro k
  obtain ⟨g,rfl⟩ := (FreeGroup.mulEquivIntOfUnique (α := Unit)).surjective k
  have e := onRow (row τ s sa hw) n g
  change (lift (row τ s sa hw) (FreeBlocks.row n g)).val * 1 = _ at e
  rw [mul_one] at e
  change (row τ s sa hw n).val g ∈ M
  rw [← e]
  exact hm _

theorem presents (hf : Free τ.positiveMap.toLinearMap (WickSpan.sides l.range s))
    (gen : ∀ M : StarSubalgebra ℂ A, Set.range l ⊆ M → (∀ i, s i ∈ M) →
      ∀ x : A, x ∈ close τ M) :
    Presents τ l (lift (row τ s sa hw)) := by
  obtain ⟨ht,hr⟩ := CombinedLaw.law τ (family τ l s) (row τ s sa hw)
    (centered τ l s sa hw) (WickJoint.closed τ _ hf)
  have eq (g) : (combine (row τ s sa hw)).val g = (lift (row τ s sa hw) g).val :=
    mul_one _
  refine ⟨fun g ne => by rw [← eq]; exact ht g ne, ?_, ?_⟩
  · have sub (i : Bool) : FreeBasis.sides l (lift (row τ s sa hw)) i ⊆
        CombinedLaw.letters (family τ l s) (row τ s sa hw) i := by
      cases i with
      | false =>
        rintro _ ⟨c,rfl⟩
        exact BoundedClosure.inc τ l.range (show l c ∈ l.range from ⟨c,rfl⟩)
      | true =>
        rintro _ ⟨g,hg,rfl⟩
        exact ⟨g,hg,eq g⟩
    intro i x w
    apply hr (i := i) (w := x)
    induction w with
    | single j a ha z => exact .single j a (sub j ha) z
    | cons a ha z ne _ ih => exact .cons a (sub _ ha) z ne ih
  · intro M hl hm x
    exact WickJoint.twice τ M (gen (BoundedClosure.algebra τ M)
      (fun _ hx => BoundedClosure.inc τ M (hl hx)) (contains τ s sa hw M hm) x)

include sa hw in
theorem exists_group (hf : Free τ.positiveMap.toLinearMap (WickSpan.sides l.range s))
    (gen : ∀ M : StarSubalgebra ℂ A, Set.range l ⊆ M → (∀ i, s i ∈ M) →
      ∀ x : A, x ∈ close τ M) :
    ∃ r : FreeGroup ℕ →* unitary A, Presents τ l r :=
  ⟨_, reindex τ l _ (presents τ l s sa hw hf gen)
    (FreeGroup.freeGroupCongr (Equiv.prodUnique ℕ Unit).symm)⟩

end
end Microstates.WickBasis
