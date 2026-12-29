import Microstates.RegularExtension
import Microstates.CharacterCorner
import Microstates.CornerWord
import Microstates.StageSplit

/-! A stage attachment as copies of a group factor supported on orthogonal
projections of the original algebra. -/
namespace Microstates.CornerFamily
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

def units : Multiplicative (Additive D) →* unitary (Alg G) :=
  (regular G).comp (m.p.comp m.a)

def rows (l : Alg P →⋆ₐ[ℂ] Alg G) (r : (C → Alg H) →⋆ₐ[ℂ] Alg G) :
    Bool → Set (Alg G)
  | false => {x | x ∈ Set.range l ∧ ∃ χ, block (units m) χ * x = x}
  | true => {x | ∃ χ, x ∈ Set.range (put r χ)}

/-- The left row condition includes off-diagonal matrix entries. -/
def Model : Prop :=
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
    CornerWord.Free (state G) (rows m l r)

set_option maxHeartbeats 4000000 in
theorem realize (hb : ∀ d, m.b d = (d,1)) (hm : Realized m) (hd : Splits D H) :
    Model m := by
  obtain ⟨θ,hin,htr,hg,hgen,hw⟩ := hm
  obtain ⟨e,et,eg⟩ := hd
  let l : Alg P →⋆ₐ[ℂ] Alg G := θ false
  let q : Alg (D × H) →⋆ₐ[ℂ] Alg G := θ true
  let r := q.comp (RegularExtension.asHom e)
  have he (d : Additive D) :
      r (fun χ => χ d • (1 : Alg H)) = (units m (Multiplicative.ofAdd d)).val := by
    have ha := eg d.toMul 1
    rw [map_one,Submonoid.coe_one] at ha
    change q (e (fun χ => χ d • (1 : Alg H))) = (regular G (m.p (m.a d.toMul))).val
    rw [m.agree,hb]
    exact (congrArg q ha).trans (hg true (d.toMul,1))
  have ht (X : C → Alg H) : (state G).positiveMap.toLinearMap (r X) =
      (Fintype.card D : ℂ)⁻¹ * ∑ χ, (state H).positiveMap.toLinearMap (X χ) :=
    (htr true (e X)).trans (et X)
  refine ⟨l,r,hin false,(show Function.Injective q from hin true).comp e.injective,
    htr false,hg false,?_,identity (units m) r he,?_,?_,?_⟩
  · intro χ
    let v : Multiplicative (Additive D) →* unitary (Alg P) := (regular P).comp m.a
    exact ⟨block v χ,transfer (units m) v l.toLinearMap (fun d => hg false (m.a d.toAdd.toMul)) χ⟩
  · exact trace r _ _ _ ht
  · intro S hl hr
    apply hgen S
    intro i
    cases i
    · exact hl
    · rintro _ ⟨x,rfl⟩
      exact generates r S hr ⟨e.symm x,congrArg q (e.apply_symm_apply x)⟩
  · apply CornerWord.compress (state G) (fun i => Set.range (θ i)) (units m)
      (base m.a m.b) (maps m.p m.q) (regular G)
    · intro i d
      refine ⟨Additive.ofMul d,?_⟩
      cases i
      · rfl
      · exact congrArg (regular G) (m.agree d).symm
    · intro i w h
      have hz := hw i w h 1
      rw [map_one,map_one,map_one,Submonoid.coe_one,one_mul] at hz
      exact hz
    · rintro (_|_) x hx
      · exact hx.1
      · obtain ⟨χ,y,rfl⟩ := hx
        exact ⟨e (Pi.single χ y),rfl⟩
    · rintro (_|_) x hx
      · exact hx.2
      · obtain ⟨χ,y,rfl⟩ := hx
        exact ⟨χ,support _ _ he χ y⟩

end
end Microstates.CornerFamily
