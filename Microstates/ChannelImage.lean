import Microstates.GraphConsistency

namespace Microstates.ChannelImage
open CStarAbsorption TimePast TraceGraph
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {S : ℝ → I → A}
    {B : StarSubalgebra ℂ A} {f : B →⋆ₐ[ℂ] A} {t : ℝ}

theorem transport {T : ℝ → I → A} (tr : ∀ a : B, τ.positiveMap (f a) = τ.positiveMap a.val)
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ i : I,
      Maps f (S s i) (T s i)) {x y : A}
    (hx : x ∈ W τ S t) (e : Maps f x y) : y ∈ W τ T t := by
  have pol : ∀ a ∈ raw S t, ∃ b ∈ raw T t, Maps f a b := by
    intro a ha
    unfold raw at ha
    induction ha using StarAlgebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨s,hs,he,i,rfl⟩ := ha
      have hj := h s hs he i
      exact ⟨_,StarAlgebra.subset_adjoin ℂ {z | ∃ r, 0 ≤ r ∧ r ≤ t ∧ ∃ k, T r k = z}
        ⟨s,hs,he,i,rfl⟩,hj⟩
    | algebraMap r =>
      exact ⟨_,(raw T t).algebraMap_mem r,⟨algebraMap ℂ B r,rfl,f.commutes r⟩⟩
    | star _ _ ih =>
      obtain ⟨b,hb,kb⟩ := ih
      exact ⟨_,star_mem hb,kb.adj⟩
    | add _ _ _ _ ih ik =>
      obtain ⟨b,hb,kb⟩ := ih
      obtain ⟨c,hc,kc⟩ := ik
      exact ⟨_,add_mem hb hc,kb.add kc⟩
    | mul _ _ _ _ ih ik =>
      obtain ⟨b,hb,kb⟩ := ih
      obtain ⟨c,hc,kc⟩ := ik
      exact ⟨_,mul_mem hb hc,kb.mul kc⟩
  intro ε he
  obtain ⟨a,ha,hd⟩ := hx ε he
  obtain ⟨b,hb,hp⟩ := pol a ha
  refine ⟨b,hb,?_⟩
  have eq := hp.distance e tr
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub] at eq
  exact lt_of_eq_of_lt eq hd

end
end Microstates.ChannelImage
