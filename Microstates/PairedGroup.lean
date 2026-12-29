import Microstates.GroupPiece
import Microstates.BundledCorner

namespace Microstates.PairedGroup
open CStarAbsorption CornerWord CornerRepresentation GroupPiece CornerGroupClosure PairedLaw
open scoped ComplexOrder
noncomputable section
variable {A B G : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Group G]
    {p : A} {q : B} (r : Rep (G := G) p) (s : Rep (G := G) q)

def both : Rep (G := G) (p,q) where
  val g := (r.val g,s.val g)
  one := Prod.ext r.one s.one
  mul g h := Prod.ext (r.mul g h) (s.mul g h)
  adj g := Prod.ext (r.adj g) (s.adj g)

variable (D : StarSubalgebra ℂ (A × B))

def graph := StarAlgebra.adjoin ℂ ((D : Set (A × B)) ∪ Set.range (both r s).val)

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
theorem algebraic {x} (hx : x ∈ graph r s D) :
    x ∈ Algebra.adjoin ℂ ((D : Set (A × B)) ∪ ((piece (both r s)).space : Set (A × B))) := by
  let U := (D : Set (A × B)) ∪ Set.range (both r s).val
  have h : U ∪ star U ⊆ U := by
    rintro a (ha | ha)
    · exact ha
    change star a ∈ U at ha
    rcases ha with ha | ⟨g,hg⟩
    · exact Or.inl (by simpa using D.star_mem' ha)
    · exact Or.inr ⟨g⁻¹,by rw [← (both r s).adj,hg,star_star]⟩
  apply Algebra.adjoin_mono _ (Algebra.adjoin_mono h hx)
  rintro a (ha | ha)
  · exact Or.inl ha
  · exact Or.inr (Submodule.subset_span ha)

variable (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)

theorem agree (hp : (p,q) ∈ D) (hn : τ.positiveMap p ≠ 0)
    (hold : Matches τ σ D)
    (hnew : ∀ g, τ.positiveMap (r.val g) = σ.positiveMap (s.val g))
    {P : Set A} {Q : Set B} (hf : Free τ (pair τ r P)) (hg : Free σ (pair σ s Q))
    (hs : ∀ x ∈ D, p*x.1*p ∈ P) (ht : ∀ x ∈ D, q*x.2*q ∈ Q) :
    Matches τ σ (graph r s D) := by
  intro z hz
  refine CornerUniqueness.unique τ σ (AlgHom.fst ℂ A B) (AlgHom.snd ℂ A B)
    D.toSubalgebra (piece (both r s)) hp hn hold ?_ hf hg ?_ ?_ (algebraic r s D hz)
  · intro x hx
    change τ.positiveMap x.1 = σ.positiveMap x.2
    change x ∈ Submodule.span ℂ (Set.range (both r s).val) at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨g,rfl⟩ := hx; exact hnew g
    | zero => simp
    | add _ _ _ _ a b => simp [a,b]
    | smul c _ _ a => simp [a]
  · rintro (_|_) x hx
    · have e : (p,q)*x*(p,q) = x := by rw [hx.2.1,hx.2.2]
      have a := hs x hx.1
      change ((p,q)*x*(p,q)).1 ∈ P at a
      rw [e] at a; exact a
    · have h := GroupPiece.project (both r s) r (StarAlgHom.fst ℂ A B) (fun _ => rfl) hx
      intro ε he
      exact ⟨x.1,h,by change ThreeSteps.gap τ x.1 x.1 < ε; simpa [ThreeSteps.gap] using he⟩
  · rintro (_|_) x hx
    · have e : (p,q)*x*(p,q) = x := by rw [hx.2.1,hx.2.2]
      have a := ht x hx.1
      change ((p,q)*x*(p,q)).2 ∈ Q at a
      rw [e] at a; exact a
    · have h := GroupPiece.project (both r s) s (StarAlgHom.snd ℂ A B) (fun _ => rfl) hx
      intro ε he
      exact ⟨x.2,h,by change ThreeSteps.gap σ x.2 x.2 < ε; simpa [ThreeSteps.gap] using he⟩

end
end Microstates.PairedGroup
