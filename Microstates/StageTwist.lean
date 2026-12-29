import Microstates.FreshStage

namespace Microstates.StageTwist
open StageModel StagePairs StageInclusion CommonStage SemidirectProduct
open Transvection (old kept)
noncomputable section
variable (n : ℕ) (w : Fin 3 → G (n+1))
  (h : ∀ j d, d ∈ D (n+4) n → Commute (inr d) (w j))

def change : common n →* common n :=
  liftStage (allLetters n) inr (fun i => letter (allLetters n) i * match i with
    | .inr (j,false) => includeNext n (w j)
    | _ => 1) (by
      intro i d hd
      apply (relation (allLetters n) i hd).mul_right
      rcases i with (j|⟨j,_|_⟩)
      · exact Commute.one_right _
      · have e := (h j d hd).map (includeNext n)
        rw [FreshStage.next_base] at e
        exact e
      · exact Commute.one_right _)

theorem fixed : (change n w h).comp (includeNext n) = includeNext n := by
  apply StageModel.unique
  · intro k
    rw [MonoidHom.comp_apply,FreshStage.next_base,change,lift_base]
  · rintro ⟨j,b⟩
    rw [MonoidHom.comp_apply,includeNext,lift_letter,change,lift_letter]
    cases b <;> exact mul_one _

theorem moved (j : Fin 3) : change n w h (includeOld n (old n j)) =
    includeOld n (old n j) * includeNext n (w j) := by
  rw [old,letters,change,lift_letter]

theorem inverse (u : Fin 3 → G (n+1))
    (hu : ∀ j d, d ∈ D (n+4) n → Commute (inr d) (u j))
    (e : ∀ j, w j * u j = 1) :
    (change n w h).comp (change n u hu) = MonoidHom.id _ := by
  have fix (x) : change n w h (change n u hu (includeNext n x)) = includeNext n x := by
    rw [← MonoidHom.comp_apply _ (includeNext n),fixed,← MonoidHom.comp_apply,fixed]
  apply StageModel.unique
  · intro k
    rw [← FreshStage.next_base]
    exact fix _
  · rintro (j|⟨j,_|_⟩)
    · simpa only [kept,includeNext,lift_letter] using fix (kept (n+1) j)
    · rw [← letters]
      change change n w h (change n u hu (includeOld n (old n j))) = includeOld n (old n j)
      rw [moved,map_mul,moved,← MonoidHom.comp_apply _ (includeNext n) (u j),fixed,
        mul_assoc,← map_mul,e,map_one,mul_one]
    · simpa only [old,includeNext,lift_letter] using fix (old (n+1) j)

set_option maxHeartbeats 800000 in
def equiv : common n ≃* common n where
  toFun := change n w h
  invFun := change n (fun j => (w j)⁻¹) (fun j d hd => (h j d hd).inv_right)
  left_inv x := DFunLike.congr_fun (inverse n (fun j => (w j)⁻¹) (fun j d hd => (h j d hd).inv_right) w h (fun j => inv_mul_cancel (w j))) x
  right_inv x := DFunLike.congr_fun (inverse n w h (fun j => (w j)⁻¹) (fun j d hd => (h j d hd).inv_right) (fun j => mul_inv_cancel (w j))) x
  map_mul' := map_mul _

end
end Microstates.StageTwist
