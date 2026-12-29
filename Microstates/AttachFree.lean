import Microstates.PairAmalgam
import Microstates.StageModel

/-! Adjoining free letters commuting with a subgroup is a pushout along that subgroup. -/
namespace Microstates.AttachFree
open PairAmalgam
noncomputable section
variable {D P G I : Type} [Group D] [Group P] [Group G]
    (a : D →* P) (p : P →* G) (x : I → G)

structure Attaches : Prop where
  commute : ∀ i d, Commute (p (a d)) (x i)
  universal : ∀ {L : Type} [Group L] (f : P →* L) (y : I → L),
    (∀ i d, Commute (f (a d)) (y i)) →
    ∃! r : G →* L, r.comp p = f ∧ ∀ i, r (x i) = y i

variable {a p x} (h : Attaches a p x)
include h

theorem central (d : D) (w : FreeGroup I) :
    Commute (p (a d)) (FreeGroup.lift x w) := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact Commute.one_right _
  | of i => rw [FreeGroup.lift_apply_of]; exact h.commute i d
  | inv_of i ih => rw [map_inv]; exact ih.inv_right
  | mul _ _ h₁ h₂ => rw [map_mul]; exact h₁.mul_right h₂

def side : D × FreeGroup I →* G where
  toFun z := p (a z.1) * FreeGroup.lift x z.2
  map_one' := by simp
  map_mul' z w := by
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul,mul_assoc]
    rw [← mul_assoc (p (a w.1)),(central h w.1 z.2).eq,mul_assoc]

theorem base (d : D) : side h (d,1) = p (a d) := by
  change p (a d) * FreeGroup.lift x 1 = _
  rw [map_one,mul_one]

theorem letter (i : I) : side h (1,FreeGroup.of i) = x i := by
  change p (a 1) * FreeGroup.lift x (FreeGroup.of i) = _
  rw [map_one,map_one,one_mul,FreeGroup.lift_apply_of]

theorem embeddings (ha : Function.Injective a) :
    Function.Injective p ∧ Function.Injective (side h) := by
  obtain ⟨r,⟨hr,hr'⟩,_⟩ := h.universal (MonoidHom.id P) (fun _ => 1)
    (fun _ _ => Commute.one_right _)
  obtain ⟨s,⟨hs,hs'⟩,_⟩ := h.universal (1 : P →* FreeGroup I) FreeGroup.of
    (fun _ _ => Commute.one_left _)
  have rp (d : P) : r (p d) = d := DFunLike.congr_fun hr d
  have sp (d : P) : s (p d) = 1 := DFunLike.congr_fun hs d
  have rf : r.comp (FreeGroup.lift x) = 1 := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,hr']; rfl
  have sf : s.comp (FreeGroup.lift x) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,hs']; rfl
  refine ⟨Function.LeftInverse.injective (g := r) rp,?_⟩
  rintro ⟨d,w⟩ ⟨e,z⟩ he
  change p (a d) * FreeGroup.lift x w = p (a e) * FreeGroup.lift x z at he
  apply Prod.ext
  · apply ha
    have er (u : FreeGroup I) : r (FreeGroup.lift x u) = 1 := DFunLike.congr_fun rf u
    simpa only [map_mul,rp,er,mul_one] using congrArg r he
  · have es (u : FreeGroup I) : s (FreeGroup.lift x u) = u := DFunLike.congr_fun sf u
    simpa only [map_mul,sp,es,one_mul] using congrArg s he

def diagram : Diagram D P (D × FreeGroup I) G where
  a := a
  b := MonoidHom.inl _ _
  p := p
  q := side h
  agree d := (base h d).symm
  glue := by
    intro L _ u v hv
    let y := fun i => v (1,FreeGroup.of i)
    have hc (i : I) (d : D) : Commute (u (a d)) (y i) := by
      rw [hv]
      exact (show Commute (d,(1 : FreeGroup I)) (1,FreeGroup.of i) from
        Prod.ext (mul_one _ |>.trans (one_mul _).symm) ((one_mul _).trans (mul_one _).symm)).map v
    obtain ⟨r,⟨hr,hx⟩,hu⟩ := h.universal u y hc
    refine ⟨r,⟨hr,?_⟩,?_⟩
    · have hw : r.comp (FreeGroup.lift x) = v.comp (MonoidHom.inr _ _) := by
        apply FreeGroup.ext_hom
        intro i
        rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,hx]; rfl
      ext1 z
      change r (p (a z.1) * FreeGroup.lift x z.2) = v z
      rw [map_mul,show r (p (a z.1)) = u (a z.1) from DFunLike.congr_fun hr _,hv,
        show r (FreeGroup.lift x z.2) = v (1,z.2) from DFunLike.congr_fun hw _,← map_mul]
      simp
    · rintro f ⟨hf,hv'⟩
      apply hu f
      refine ⟨hf,fun i => ?_⟩
      rw [← letter h i]
      exact DFunLike.congr_fun hv' _

end
end Microstates.AttachFree
