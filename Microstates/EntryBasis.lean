import Microstates.EntryGeneration
import Microstates.CornerClosure
import Microstates.CornerGroupClosure
import Microstates.SupportedHaar

namespace Microstates.EntryBasis
open CStarAbsorption WickBasis CombinedRepresentation CornerRepresentation ProjectionCorner
  CornerTrace CornerJet MomentClosure EntryPair MatrixFrame
open scoped ComplexOrder
noncomputable section
variable {A G : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Group G]
  (τ : FaithfulTracialState A) (B : StarSubalgebra ℂ A)

theorem cyclic [Nontrivial A] (e : G ≃* FreeGroup (ℕ × Unit)) (Y : ℕ → A)
    (sa : ∀ n, IsSelfAdjoint (Y n))
    (hw : ∀ n, WickChain.Standard τ.positiveMap.toLinearMap (Y n))
    (hf : FreeConjugation.Free τ.positiveMap.toLinearMap (WickSpan.sides B Y)) :
    ∃ (r : Rep (G := G) (1 : A)) (T : Bool → Set A),
      (∀ g, g ≠ 1 → τ.positiveMap (r.val g) = 0) ∧ CornerWord.Free τ T ∧
      (∀ x ∈ B, x ∈ T false) ∧ (∀ g, g ≠ 1 → r.val g ∈ T true) ∧
      ∀ M : StarSubalgebra ℂ A, (∀ g, r.val g ∈ M) → ∀ n, Y n ∈ close τ M := by
  let R := row τ Y sa hw
  let D := fun i => close τ (WickSpan.sides B Y i)
  obtain ⟨ht,free⟩ := CombinedLaw.law τ D R
    (centered τ (StarAlgHom.id ℂ A) Y sa hw) (WickJoint.closed τ _ hf)
  let r : Rep (G := G) (1 : A) := FreeBasis.rep ((lift R).comp e.toMonoidHom)
  have eq (g : G) : (combine R).val (e g) = r.val g := mul_one _
  have ne (g : G) (hg : g ≠ 1) : e g ≠ 1 := fun a => hg (e.injective (a.trans (map_one e).symm))
  refine ⟨r,_,fun g hg => by rw [← eq]; exact ht _ (ne g hg),free,
    fun _ hx => BoundedClosure.inc τ B hx,fun g hg => ⟨e g,ne g hg,eq g⟩,?_⟩
  intro M hr
  apply WickBasis.contains τ Y sa hw M
  intro g
  obtain ⟨k,rfl⟩ := e.surjective g
  exact hr k

variable {I : Type} [Fintype I] {s : Support A} {u : I → A}

theorem build (h : Units s B u) (hp : s.p ∈ B) (one : ∑ i, star (u i)*u i = 1)
    (fr : Frame τ B) (f : ℕ ≃ ℕ × I × I) (e : G ≃* FreeGroup (ℕ × Unit)) :
    ∃ r : Rep (G := G) s.p, (∀ g, g ≠ 1 → τ.positiveMap (r.val g) = 0) ∧
      CornerWord.Free τ (CornerGroupClosure.pair τ r (SupportedHaar.compressed s B)) ∧
      ∀ M : StarSubalgebra ℂ A, B ≤ M → (∀ g, r.val g ∈ M) → ∀ x, x ∈ close τ M := by
  letI : Nontrivial (space s) := ⟨⟨1,0,fun a => s.ne (congrArg Subtype.val a)⟩⟩
  obtain ⟨Y,sa,hw,hf,gen⟩ := EntryGeneration.extract τ hp one fr h f
  obtain ⟨r,T,hz,free,sub,mem,back⟩ := cyclic (state s τ) (base s B hp) e Y sa hw hf
  let R : Rep (G := G) s.p := {
    val g := (r.val g).val
    one := congrArg Subtype.val r.one
    mul g k := congrArg Subtype.val (r.mul g k)
    adj g := congrArg Subtype.val (r.adj g) }
  have z (g) (ng : g ≠ 1) : τ.positiveMap (R.val g) = 0 := by
    change τ.positiveMap (r.val g).val = 0
    rw [restore s τ (r.val g),hz g ng,mul_zero]
  let U : Bool → Set A := fun i => if i then {x | ∃ g, g ≠ 1 ∧ R.val g = x}
    else SupportedHaar.compressed s B
  have a : CornerWord.Free τ U := by
    refine CornerClosure.move s τ T U ?_ free
    intro i
    cases i with
    | false =>
      simp only [U,Bool.false_eq_true,if_false]
      rintro _ ⟨b,hb,rfl⟩
      exact ⟨cut s b,sub _ (B.mul_mem (B.mul_mem hp hb) hp),rfl⟩
    | true =>
      simp only [U,ite_true]
      rintro _ ⟨g,ng,rfl⟩
      exact ⟨_,mem g ng,rfl⟩
  refine ⟨R,z,CornerGroupClosure.extend τ R (S := U) (positive s τ).ne' z
    (fun g ng => ⟨g,ng,rfl⟩) a,?_⟩
  intro M incl hr
  exact gen M incl (fun n => CornerClosure.up s τ M (incl hp)
    (back (base s M (incl hp)) hr n))

end
end Microstates.EntryBasis
