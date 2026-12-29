import Microstates.TraceGraphLimit

namespace Microstates.GraphConsistency
open CStarAbsorption Filter TraceGraph TimePast
open scoped ComplexOrder Topology
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {S : ℝ → I → A} {s t : ℝ}
    {f : W τ S s →⋆ₐ[ℂ] A} {g : W τ S t →⋆ₐ[ℂ] A}
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem agree (hf : ∀ z, τ.positiveMap (f z) = τ.positiveMap z.val)
    (hg : ∀ z, τ.positiveMap (g z) = τ.positiveMap z.val)
    (hst : s ≤ t) (h : ∀ r, 0 ≤ r → r ≤ s → ∀ i,
      ∃ y, Maps f (S r i) y ∧ Maps g (S r i) y)
    {x y : A} (e : Maps f x y) : Maps g x y := by
  have pol : ∀ a ∈ raw S s, ∃ b, Maps f a b ∧ Maps g a b := by
    intro a ha
    unfold raw at ha
    induction ha using StarAlgebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨r,hr,he,i,rfl⟩ := ha
      exact h r hr he i
    | algebraMap r =>
      exact ⟨algebraMap ℂ A r,⟨algebraMap ℂ _ r,rfl,f.commutes r⟩,
        ⟨algebraMap ℂ _ r,rfl,g.commutes r⟩⟩
    | star _ _ ih =>
      obtain ⟨b,hb,kb⟩ := ih
      exact ⟨_,hb.adj,kb.adj⟩
    | add _ _ _ _ ih ik =>
      obtain ⟨b,hb,kb⟩ := ih
      obtain ⟨c,hc,kc⟩ := ik
      exact ⟨_,hb.add hc,kb.add kc⟩
    | mul _ _ _ _ ih ik =>
      obtain ⟨b,hb,kb⟩ := ih
      obtain ⟨c,hc,kc⟩ := ik
      exact ⟨_,hb.mul hc,kb.mul kc⟩
  have hx : x ∈ W τ S s := by
    obtain ⟨a,rfl,_⟩ := e
    exact a.property
  obtain ⟨p,hp,lim⟩ := mem_closure_iff_seq_limit.mp ((BoundedClosure.mem τ (raw S s)).mp hx)
  choose a ha he using hp
  have l : Tendsto (fun n => J (a n)) atTop (𝓝 (J x)) := by
    simp only [he]
    exact lim
  choose b hb kb using fun n => pol (a n) (ha n)
  apply TraceGraphLimit.pass hg kb (TimePast.mono τ S hst hx) l
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [fun i => (hb i).distance e hf]
  exact tendsto_iff_dist_tendsto_zero.mp l

end
end Microstates.GraphConsistency
