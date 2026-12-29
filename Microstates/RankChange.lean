import Microstates.AttachmentModel

namespace Microstates.RankChange
open CStarAbsorption SummandFree AttachmentModel
open scoped ComplexOrder
noncomputable section
variable {A C M N I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra C] [PartialOrder C] [CStarAlgebra M] [PartialOrder M]
  [CStarAlgebra N] [PartialOrder N] {γ : FaithfulTracialState C}
  {μ : FaithfulTracialState M} {ν : FaithfulTracialState N} {τ : FaithfulTracialState A}
  {p : I → C} {w : I → ℂ}

theorem replace (h : Realizes γ μ p w τ) (e : N ≃⋆ₐ[ℂ] M)
    (he : ∀ x, μ.positiveMap (e x) = ν.positiveMap x) :
    Realizes γ ν p w τ := by
  obtain ⟨l,f,k,t,old,tr⟩ := h
  let g := fun i => (f i).comp e.toAlgEquiv.toLinearEquiv.toLinearMap
  have unit (i) : g i 1 = f i 1 := congrArg (f i) (map_one e)
  have sub (i) : Set.range (g i) ⊆ Set.range (f i) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨e x,rfl⟩
  have inc (i) : rest l.range g i ≤ rest l.range f i := by
    apply StarAlgebra.adjoin_le
    rintro x (hx|⟨j,ne,hx⟩)
    · exact StarAlgebra.subset_adjoin ℂ _ (Or.inl hx)
    · exact StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨j,ne,sub j hx⟩)
  have mono (i b) : compressed l.range g i b ⊆ compressed l.range f i b := by
    cases b
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,inc i hx,by rw [unit]⟩
    · exact sub i
  refine ⟨l,g,⟨k.onto,?_,?_,?_,?_,?_⟩,t,fun i => (old i).trans (unit i).symm,?_⟩
  · intro i x y
    exact (congrArg (f i) (map_mul e x y)).trans (k.mult i _ _)
  · intro i x
    exact (congrArg (f i) (map_star e x)).trans (k.adj i _)
  · intro i
    rw [unit]; exact k.weight i
  · intro S hl hg
    apply k.generate S hl
    rintro i _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := e.surjective x
    exact hg i ⟨y,rfl⟩
  · intro i b x hx
    have H := k.free i
    apply H (i := b) (w := x)
    induction hx with
    | single j a ha z => exact .single j a (mono i j ha) z
    | cons a ha z ne _ ih => exact .cons a (mono i _ ha) z ne ih
  · intro i x
    exact (tr i (e x)).trans (congrArg (w i * ·) (he x))

end
end Microstates.RankChange
