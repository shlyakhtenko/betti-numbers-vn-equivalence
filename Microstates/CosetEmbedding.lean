import Microstates.StageModel

/-! Injective connecting maps, before precomposing by word transvections. -/
namespace Microstates.CosetEmbedding
open StageModel SemidirectProduct
noncomputable section
variable {K L I : Type*} [Group K] [Group L]
    (D : I → Subgroup K) (E : I → Subgroup L)
    (f : K →* L) (a : I → L)
    (h : ∀ i g, g ∈ D i ↔ (a i)⁻¹ * f g * a i ∈ E i)

include h in
theorem same (i : I) (b c : K) :
    ((b : K ⧸ D i) = ↑c) ↔ ((↑(f b * a i) : L ⧸ E i) = ↑(f c * a i)) := by
  rw [QuotientGroup.eq,QuotientGroup.eq,h,map_mul,map_inv,mul_inv_rev]
  simp only [mul_assoc]

def label (p : Labels D) : Labels E :=
  ⟨p.1,Quotient.lift (fun g : K => (↑(f g * a p.1) : L ⧸ E p.1))
    (fun b c e => (same D E f a h p.1 b c).mp (Quotient.sound e)) p.2⟩

theorem injective_label : Function.Injective (label D E f a h) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  have e : i = j := congrArg Sigma.fst he
  subst j
  induction u using QuotientGroup.induction_on with
  | _ b =>
    induction v using QuotientGroup.induction_on with
    | _ c =>
      exact congrArg (Sigma.mk i) ((same D E f a h i b c).mpr
        (sigma_mk_injective (β := fun i => L ⧸ E i) (i := i) he))

def hom : Stage D →* Stage E :=
  SemidirectProduct.map (FreeGroup.map (label D E f a h)) f (by
    intro g
    apply FreeGroup.ext_hom
    rintro ⟨i,u⟩
    induction u using QuotientGroup.induction_on with
    | _ b =>
      simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,on_basis,FreeGroup.map.of]
      change FreeGroup.of (⟨i,↑(f (g*b)*a i)⟩ : Labels E) =
        action E (f g) (FreeGroup.of ⟨i,↑(f b*a i)⟩)
      rw [on_basis,map_mul,mul_assoc])

theorem injective (hf : Function.Injective f) :
    Function.Injective (hom D E f a h) := by
  intro x y he
  apply SemidirectProduct.ext
  · exact FreeGroup.map_injective (injective_label D E f a h) (congrArg SemidirectProduct.left he)
  · exact hf (congrArg SemidirectProduct.right he)

theorem proper (hf : ¬ Function.Surjective f) :
    ¬ Function.Surjective (hom D E f a h) := by
  intro hs
  apply hf
  intro g
  obtain ⟨x,hx⟩ := hs (inr g)
  exact ⟨x.right,congrArg SemidirectProduct.right hx⟩

theorem generator (i : I) :
    hom D E f a h (letter D i) = inr (a i) * letter E i * (inr (a i))⁻¹ := by
  rw [letter,hom,SemidirectProduct.map_inl,FreeGroup.map.of]
  change inl (FreeGroup.of (⟨i,↑(f 1*a i)⟩ : Labels E)) = _
  rw [map_one,one_mul,conjugate,map_inv]

end
end Microstates.CosetEmbedding
