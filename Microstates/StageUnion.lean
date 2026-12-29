import Microstates.StageModel

/-! Adding a disjoint family of letters to a stage. -/
namespace Microstates.StageUnion
open StageModel SemidirectProduct
noncomputable section
variable {K I J : Type*} [Group K] (D : I → Subgroup K) (E : J → Subgroup K)

abbrev both := Sum.elim D E

def left : Stage D →* Stage (both D E) :=
  liftStage D inr (fun i => letter (both D E) (.inl i))
    (fun i _ h => relation (both D E) (.inl i) h)

def right : Stage E →* Stage (both D E) :=
  liftStage E inr (fun j => letter (both D E) (.inr j))
    (fun j _ h => relation (both D E) (.inr j) h)

theorem left_base (k : K) : left D E (inr k) = inr k := lift_base _ _ _ _ _
theorem right_base (k : K) : right D E (inr k) = inr k := lift_base _ _ _ _ _
theorem left_letter (i : I) : left D E (letter D i) = letter (both D E) (.inl i) :=
  lift_letter _ _ _ _ _
theorem right_letter (j : J) : right D E (letter E j) = letter (both D E) (.inr j) :=
  lift_letter _ _ _ _ _

variable {L : Type*} [Group L] (p : Stage D →* L) (q : Stage E →* L)
    (h : ∀ k : K, p (inr k) = q (inr k))

def glue : Stage (both D E) →* L :=
  liftStage (both D E) (p.comp inr) (Sum.elim (fun i => p (letter D i)) (fun j => q (letter E j)))
    (by
      rintro (i|j) k hk
      · exact (relation D i hk).map p
      · rw [MonoidHom.comp_apply,h]
        exact (relation E j hk).map q)

include h in
theorem glue_left : (glue D E p q h).comp (left D E) = p := by
  apply StageModel.unique
  · intro k; rw [MonoidHom.comp_apply,left_base,glue,lift_base]; rfl
  · intro i; rw [MonoidHom.comp_apply,left_letter,glue,lift_letter]; rfl

include h in
theorem glue_right : (glue D E p q h).comp (right D E) = q := by
  apply StageModel.unique
  · intro k; rw [MonoidHom.comp_apply,right_base,glue,lift_base,MonoidHom.comp_apply,h]
  · intro j; rw [MonoidHom.comp_apply,right_letter,glue,lift_letter]; rfl

theorem unique (a b : Stage (both D E) →* L)
    (ha : a.comp (left D E) = b.comp (left D E))
    (hb : a.comp (right D E) = b.comp (right D E)) : a = b := by
  apply StageModel.unique
  · intro k; rw [← left_base D E k]; exact DFunLike.congr_fun ha _
  · rintro (i|j)
    · rw [← left_letter]; exact DFunLike.congr_fun ha _
    · rw [← right_letter]; exact DFunLike.congr_fun hb _

theorem left_injective : Function.Injective (left D E) := by
  let q := (inr : K →* Stage D).comp (rightHom (φ := action E))
  have h : ∀ k : K, MonoidHom.id (Stage D) (inr k) = q (inr k) := fun _ => rfl
  exact Function.LeftInverse.injective (g := glue D E _ q h)
    (fun x => DFunLike.congr_fun (glue_left D E _ q h) x)

theorem right_injective : Function.Injective (right D E) := by
  let p := (inr : K →* Stage E).comp (rightHom (φ := action D))
  have h : ∀ k : K, p (inr k) = MonoidHom.id (Stage E) (inr k) := fun _ => rfl
  exact Function.LeftInverse.injective (g := glue D E p _ h)
    (fun x => DFunLike.congr_fun (glue_right D E p _ h) x)

end
end Microstates.StageUnion
