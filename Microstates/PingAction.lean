import Microstates.PingLabels

namespace Microstates.PingAction
open PingLabels Equiv
noncomputable section
variable {B G : Type} [Group B] [Group G] (f : B →* G) (i : Bool)

abbrev Space (B : Type) := B × Label

def transport (e : G × Other i ≃ Space B) : G →* Perm (Space B) where
  toFun g := (e.symm.trans ((Equiv.mulLeft g).prodCongr (Equiv.refl _))).trans e
  map_one' := by
    ext x : 1
    change e (1 * (e.symm x).1,(e.symm x).2) = x
    rw [one_mul,Prod.mk.eta,apply_symm_apply]
  map_mul' g k := by
    ext x : 1
    change e ((g*k)*(e.symm x).1,(e.symm x).2) =
      e (g*(e.symm (e (k*(e.symm x).1,(e.symm x).2))).1,
        (e.symm (e (k*(e.symm x).1,(e.symm x).2))).2)
    rw [symm_apply_apply,mul_assoc]

omit [Group B] in
theorem act (e : G × Other i ≃ Space B) (g k : G) (x : Other i) :
    transport i e g (e (k,x)) = e (g*k,x) := by
  change e (g*(e.symm (e (k,x))).1,(e.symm (e (k,x))).2) = _
  rw [symm_apply_apply]

theorem exists_action [Countable G] (hf : Function.Injective f) (hp : ¬ Function.Surjective f) :
    ∃ a : G →* Perm (Space B),
      (∀ b x, a (f b) x = (b*x.1,x.2)) ∧
      ∀ g, g ∉ f.range → ∀ x : Space B, x.2.1 ≠ some i → (a g x).2.1 = some i := by
  obtain ⟨T,hT,ho⟩ := f.range.exists_isComplement_right 1
  let o : T := ⟨1,ho⟩
  let u : B ≃ f.range := (MonoidHom.ofInjective hf).toEquiv
  let v : B × T ≃ G := (u.prodCongr (Equiv.refl T)).trans hT.equiv.symm
  have val (b : B) (t : T) : v (b,t) = f b * t.val := rfl
  have ht : ∃ t, t ≠ o := by
    by_contra! he
    apply hp
    intro g
    obtain ⟨⟨b,t⟩,rfl⟩ := v.surjective g
    exact ⟨b,by rw [he t,val]; exact (mul_one _).symm⟩
  obtain ⟨l,h0,h1⟩ := label_equiv i o ht
  let e : G × Other i ≃ Space B :=
    ((v.symm.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)).trans
      ((Equiv.refl _).prodCongr l)
  have hv (b : B) (t : T) (x : Other i) : e (f b*t.val,x) = (b,l (t,x)) := by
    rw [← val]
    simp [e]
  have hb (b : B) (x : Other i) : e (f b,x) = (b,x.val) := by
    simpa only [show o.val = 1 from rfl,mul_one,h0] using hv b o x
  refine ⟨transport i e,?_,?_⟩
  · intro b y
    obtain ⟨⟨k,x⟩,rfl⟩ := e.surjective y
    obtain ⟨⟨c,t⟩,rfl⟩ := v.surjective k
    rw [act,val,← mul_assoc,← map_mul,hv,hv]
  · rintro g hg ⟨b,y⟩ hy
    let x : Other i := ⟨y,hy⟩
    change (transport i e g (b,x.val)).2.1 = _
    rw [← hb,act]
    obtain ⟨⟨c,t⟩,he⟩ := v.surjective (g*f b)
    have ne : t ≠ o := by
      intro ht'
      rw [ht',val,show o.val = 1 from rfl,mul_one] at he
      exact hg ⟨c*b⁻¹,by rw [map_mul,map_inv,he,mul_inv_cancel_right]⟩
    rw [← he,val,hv]
    exact h1 t ne x

end
end Microstates.PingAction
