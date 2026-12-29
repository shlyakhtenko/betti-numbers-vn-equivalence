import Microstates.WickBasis

namespace Microstates.CyclicHaar
open CStarAbsorption WickChain WickSpan WickBasis WickCalculus CornerRepresentation
  MomentClosure JointCornerWord
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (τ : FaithfulTracialState A) (B : StarSubalgebra ℂ A)
    (s : ℕ → A) (sa : ∀ n, IsSelfAdjoint (s n))
    (hw : ∀ n, Standard τ.positiveMap.toLinearMap (s n))

theorem inside (M : StarSubalgebra ℂ A) (h : s 0 ∈ M) (g : FreeGroup Unit) :
    (row τ s sa hw 0).val g ∈ close τ M := by
  apply WickJoint.normClose
  exact WickGeneration.inside (sa 0) (WickNorm.bound τ (sa 0) (hw 0)) M h
    ((fourier ((FreeGroup.mulEquivIntOfUnique g).toAdd) : C(UnitAddCircle, ℂ)).comp
      ⟨fun z => SemicirclePhase.phase z.val,
        SemicirclePhase.continuous_phase.comp continuous_subtype_val⟩)

theorem contains (M : StarSubalgebra ℂ A) (h : ∀ g, (row τ s sa hw 0).val g ∈ M) :
    s 0 ∈ close τ M := by
  apply WickGeneration.generates τ (sa 0) (WickNorm.bound τ (sa 0) (hw 0)) (hw 0) M
  intro k
  obtain ⟨g,rfl⟩ := (FreeGroup.mulEquivIntOfUnique (α := Unit)).surjective k
  exact h g

def letters (B : Set A) {p : A} (r : Rep (G := FreeGroup Unit) p) : Bool → Set A
  | false => B
  | true => {x | ∃ g, g ≠ 1 ∧ r.val g = x}

theorem trace (g : FreeGroup Unit) (ne : g ≠ 1) :
    τ.positiveMap ((row τ s sa hw 0).val g) = 0 := by
  apply WickHaar.haar τ (sa 0) (hw 0) (FreeGroup.mulEquivIntOfUnique g)
  exact fun e => ne (FreeGroup.mulEquivIntOfUnique.injective (e.trans (map_one _).symm))

theorem free (hf : FreeConjugation.Free τ.positiveMap.toLinearMap (WickSpan.sides B s)) :
    CornerWord.Free τ (letters B (row τ s sa hw 0)) := by
  let f : Bool → Option ℕ := fun i => if i then some 0 else none
  have inj : Function.Injective f := by intro i j; cases i <;> cases j <;> simp [f]
  let D := fun i => close τ (WickSpan.sides B s i)
  have sub (i) : letters B (row τ s sa hw 0) i ⊆ D (f i) := by
    cases i with
    | false => exact fun _ hx => BoundedClosure.inc τ B hx
    | true =>
      rintro _ ⟨g,_,rfl⟩
      exact inside τ s sa hw (WickSpan.sides B s (some 0))
        (StarAlgebra.subset_adjoin ℂ {s 0} (Set.mem_singleton _)) g
  intro i x h
  apply WickJoint.closed τ _ hf (i := f i)
  induction h with
  | single j x hx z => exact .single trivial (sub j hx) z
  | @cons i j w x hx z ne _ ih => exact .cons trivial (sub i hx) z (inj.ne ne) ih

end
end Microstates.CyclicHaar
