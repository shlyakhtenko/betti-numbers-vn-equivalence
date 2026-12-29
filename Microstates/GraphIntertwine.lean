import Microstates.GraphConsistency

namespace Microstates.GraphIntertwine
open CStarAbsorption TraceGraph TimePast
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (S : ℝ → I → A) (t : ℝ)
    (f a : W τ S t →⋆ₐ[ℂ] A) (b : W τ S t →⋆ₐ[ℂ] W τ S t)

theorem transport (hf : ∀ x, τ.positiveMap (f x) = τ.positiveMap x.val)
    (ha : ∀ x, τ.positiveMap (a x) = τ.positiveMap x.val)
    (hb : ∀ x, τ.positiveMap (b x).val = τ.positiveMap x.val)
    (hm : ∀ x, f x ∈ W τ S t)
    (h : ∀ s, 0 ≤ s → s ≤ t → ∀ i, ∃ y z,
      Maps f (S s i) y ∧ Maps a y z ∧ Maps (f.comp b) (S s i) z)
    {x y z : A} (hx : Maps f x y) (hy : Maps a y z) : Maps (f.comp b) x z := by
  let g := a.comp (f.codRestrict (W τ S t) hm)
  have comp {p q r : A} (e : Maps f p q) (d : Maps a q r) : Maps g p r := by
    obtain ⟨v,rfl,rfl⟩ := e
    exact ⟨v,rfl,(Maps.unique (f := a) ⟨⟨f v,hm v⟩,rfl,rfl⟩ d)⟩
  refine GraphConsistency.agree (τ := τ) (S := S) (f := g)
    (fun v => (ha ⟨f v,hm v⟩).trans (hf v))
    (fun v => (hf (b v)).trans (hb v)) le_rfl ?_ (comp hx hy)
  intro s hs he i
  obtain ⟨p,q,e,d,k⟩ := h s hs he i
  exact ⟨q,comp e d,k⟩

end
end Microstates.GraphIntertwine
