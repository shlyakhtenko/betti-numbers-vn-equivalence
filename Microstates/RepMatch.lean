import Microstates.RepPiece

namespace Microstates.RepMatch
open CStarAbsorption CornerWord CornerRepresentation RepPiece PairedLaw CornerGroupClosure
open scoped ComplexOrder
noncomputable section
variable {A B G : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Group G]
  (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)
  {p : A} {q : B} (r : Rep (G := G) p) (u : Rep (G := G) q)

def both : Rep (G := G) (p,q) where
  val g := (r.val g,u.val g)
  one := Prod.ext r.one u.one
  mul g h := Prod.ext (r.mul g h) (u.mul g h)
  adj g := Prod.ext (r.adj g) (u.adj g)

omit [PartialOrder A] [StarOrderedRing A] in
theorem image (f : A →ₗ[ℂ] B) (e : ∀ g, f (r.val g) = u.val g)
    {x} (hx : x ∈ (piece r).space) : f x ∈ space σ u := by
  intro ε he
  refine ⟨f x,?_,by simpa [ThreeSteps.gap] using he⟩
  change f x ∈ Submodule.span ℂ (Set.range u.val)
  change x ∈ Submodule.span ℂ (Set.range r.val) at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨g,rfl⟩ := h
    exact Submodule.subset_span ⟨g,(e g).symm⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ c a

omit [StarOrderedRing A] [StarOrderedRing B] in
theorem marginal (h : τ.positiveMap p = σ.positiveMap q)
    (hr : ∀ g, g ≠ 1 → τ.positiveMap (r.val g) = 0)
    (hu : ∀ g, g ≠ 1 → σ.positiveMap (u.val g) = 0)
    (x) (hx : x ∈ (piece (both r u)).space) :
    τ.positiveMap x.1 = σ.positiveMap x.2 := by
  change x ∈ Submodule.span ℂ (Set.range (both r u).val) at hx
  induction hx using Submodule.span_induction with
  | mem x a =>
    obtain ⟨g,rfl⟩ := a
    change τ.positiveMap (r.val g) = σ.positiveMap (u.val g)
    by_cases hg : g = 1
    · rw [hg,r.one,u.one,h]
    · rw [hr g hg,hu g hg]
  | zero => simp
  | add _ _ _ _ a b => simp [map_add,a,b]
  | smul c _ _ a => simp [map_smul,a]

theorem agree (D : StarSubalgebra ℂ (A × B)) (hp : (p,q) ∈ D)
    (hn : τ.positiveMap p ≠ 0) (old : Matches τ σ D)
    (hr : ∀ g, g ≠ 1 → τ.positiveMap (r.val g) = 0)
    (hu : ∀ g, g ≠ 1 → σ.positiveMap (u.val g) = 0)
    {S : Bool → Set A} {T : Bool → Set B} (hf : Free τ S) (hg : Free σ T)
    (hs : ∀ x ∈ D, p*x.1*p ∈ S false) (ht : ∀ x ∈ D, q*x.2*q ∈ T false)
    (a : ∀ g, g ≠ 1 → r.val g ∈ S true) (b : ∀ g, g ≠ 1 → u.val g ∈ T true) :
    Matches τ σ (StarAlgebra.adjoin ℂ ((D : Set (A × B)) ∪ Set.range (both r u).val)) := by
  have e : τ.positiveMap p = σ.positiveMap q := old _ hp
  have h := CornerGroupClosure.extend τ r hn hr a hf
  have k := CornerGroupClosure.extend σ u (e ▸ hn : σ.positiveMap q ≠ 0) hu b hg
  intro z hz
  refine CornerUniqueness.unique τ σ (AlgHom.fst ℂ A B) (AlgHom.snd ℂ A B)
    D.toSubalgebra (piece (both r u)) hp hn old (marginal τ σ r u e hr hu) h k ?_ ?_
    (algebraic (both r u) D hz)
  · rintro (_|_) x hx
    · have eq : (p,q)*x*(p,q) = x := by rw [hx.2.1,hx.2.2]
      have w := hs x hx.1
      change ((p,q)*x*(p,q)).1 ∈ S false at w
      rw [eq] at w
      exact w
    · exact image τ (both r u) r (LinearMap.fst ℂ A B) (fun _ => rfl) hx
  · rintro (_|_) x hx
    · have eq : (p,q)*x*(p,q) = x := by rw [hx.2.1,hx.2.2]
      have w := ht x hx.1
      change ((p,q)*x*(p,q)).2 ∈ T false at w
      rw [eq] at w
      exact w
    · exact image σ (both r u) u (LinearMap.snd ℂ A B) (fun _ => rfl) hx

end
end Microstates.RepMatch
