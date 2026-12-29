import Microstates.StageUnion
import Microstates.CosetEmbedding

namespace Microstates.StagePushout
open StageModel SemidirectProduct
noncomputable section
variable {A K I J L : Type*} [Group A] [Group K] [Group L]
    (D : I → Subgroup A) (E : J → Subgroup K) (F : J → Subgroup A)
    (f : K →* A) (hf : Function.Injective f) (h : ∀ i, (E i).map f = F i)

include hf h in
theorem compatible (j : J) (g : K) : g ∈ E j ↔ (1 : A)⁻¹ * f g * 1 ∈ F j := by
  rw [inv_one,one_mul,mul_one,← h]
  exact ⟨fun hg => ⟨g,hg,rfl⟩,fun ⟨b,hb,e⟩ => hf e ▸ hb⟩

def extend := CosetEmbedding.hom E F f (fun _ => 1) (compatible E F f hf h)

theorem base (k : K) : extend E F f hf h (inr k) = inr (f k) := by
  rw [extend,CosetEmbedding.hom,SemidirectProduct.map_inr]

theorem generator (j : J) : extend E F f hf h (letter E j) = letter F j := by
  rw [extend,CosetEmbedding.generator,map_one,one_mul,inv_one,mul_one]

def includeRight := (StageUnion.right D F).comp (extend E F f hf h)

theorem injective : Function.Injective (includeRight D E F f hf h) :=
  (StageUnion.right_injective D F).comp (CosetEmbedding.injective _ _ _ _ _ hf)

theorem agrees (k : K) :
    includeRight D E F f hf h (inr k) = StageUnion.left D F (inr (f k)) := by
  rw [includeRight,MonoidHom.comp_apply,base,StageUnion.right_base,StageUnion.left_base]

variable (p : Stage D →* L) (q : Stage E →* L)
    (hc : ∀ k : K, p (inr (f k)) = q (inr k))

def enlarged := liftStage F (p.comp inr) (fun j => q (letter E j)) (by
  intro j a ha
  rw [← h] at ha
  obtain ⟨k,hk,rfl⟩ := ha
  rw [MonoidHom.comp_apply,hc]
  exact (relation E j hk).map q)

theorem universal (hc : ∀ k : K, p (inr (f k)) = q (inr k)) :
    ∃! a : Stage (StageUnion.both D F) →* L,
      a.comp (StageUnion.left D F) = p ∧ a.comp (includeRight D E F f hf h) = q := by
  let b := enlarged D E F f h p q hc
  have hb : ∀ g : A, p (inr g) = b (inr g) := by
    intro g
    unfold b enlarged
    rw [lift_base]; rfl
  have he : b.comp (extend E F f hf h) = q := by
    apply StageModel.unique
    · intro k; rw [MonoidHom.comp_apply,base,← hb,hc]
    · intro j; rw [MonoidHom.comp_apply,generator]; unfold b enlarged; rw [lift_letter]
  refine ⟨StageUnion.glue D F p b hb,⟨StageUnion.glue_left D F p b hb,?_⟩,?_⟩
  · rw [includeRight,← MonoidHom.comp_assoc,StageUnion.glue_right,he]
  intro a ha
  apply StageUnion.unique
  · rw [ha.1,StageUnion.glue_left]
  rw [StageUnion.glue_right]
  apply StageModel.unique
  · intro g
    rw [MonoidHom.comp_apply,StageUnion.right_base,← hb,← ha.1,MonoidHom.comp_apply,
      StageUnion.left_base]
  · intro j
    have eq := DFunLike.congr_fun ha.2 (letter E j)
    rw [MonoidHom.comp_apply,includeRight,MonoidHom.comp_apply,generator] at eq
    rw [MonoidHom.comp_apply,eq]
    unfold b enlarged
    rw [lift_letter]

end
end Microstates.StagePushout
