import Microstates.StageFinite
import Mathlib.GroupTheory.Subgroup.Centralizer

namespace Microstates.StageProduct
open StageModel SemidirectProduct
noncomputable section
variable (D : Type*) [Group D] {K I : Type*} [Group K] (H : I → Subgroup K)

def family (i : I) : Subgroup (D × K) := (H i).comap (MonoidHom.snd _ _)
abbrev Big := Stage (family D H)

def left : D →* Big D H := inr.comp (MonoidHom.inl D K)

def right : Stage H →* Big D H :=
  liftStage H (inr.comp (MonoidHom.inr D K)) (letter (family D H))
    (fun i k hk => relation (family D H) i (g := (1,k)) hk)

theorem central (d : D) (x : Stage H) : Commute (right D H x) (left D H d) := by
  let C := Subgroup.centralizer ({left D H d} : Set (Big D H))
  have e : C.comap (right D H) = ⊤ := by
    apply StageFinite.generated
    · intro k
      rw [Subgroup.mem_comap,Subgroup.mem_centralizer_singleton_iff,right,lift_base]
      exact congrArg (inr : D × K →* Big D H)
        (show (1,k)*(d,1) = (d,1)*(1,k) by simp)
        |> fun h => by rw [map_mul,map_mul] at h; exact h
    · intro i
      rw [Subgroup.mem_comap,Subgroup.mem_centralizer_singleton_iff,right,lift_letter]
      exact (relation (family D H) i (g := (d,1)) (H i).one_mem).symm.eq
  have hx : right D H x ∈ C := show x ∈ C.comap (right D H) from e.symm ▸ Subgroup.mem_top x
  exact Subgroup.mem_centralizer_singleton_iff.mp hx

def join : D × Stage H →* Big D H where
  toFun x := left D H x.1 * right D H x.2
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul,mul_assoc]
    rw [← mul_assoc (left D H y.1),(central D H y.1 x.2).symm.eq,mul_assoc]

theorem base (d : D) (k : K) : join D H (d,inr k) = inr (d,k) := by
  change inr (d,1) * right D H (inr k) = _
  rw [right,lift_base]
  change inr (d,1) * inr (1,k) = _
  rw [← map_mul]; simp

theorem generator (i : I) : join D H (1,letter H i) = letter (family D H) i := by
  change left D H 1 * right D H (letter H i) = _
  rw [map_one,one_mul,right,lift_letter]

def splitBase : D × K →* D × Stage H := (MonoidHom.id D).prodMap inr

def splitMap : Big D H →* D × Stage H :=
  liftStage (family D H) (splitBase D H) (fun i => (1,letter H i)) (by
    rintro i ⟨d,k⟩ hk
    exact Prod.ext (Commute.one_right d).eq (relation H i (g := k) hk).eq)

theorem bijective : Function.Bijective (join D H) := by
  have a : (splitMap D H).comp (right D H) = MonoidHom.inr D (Stage H) := by
    apply StageModel.unique
    · intro k
      rw [MonoidHom.comp_apply,right,lift_base,MonoidHom.comp_apply,splitMap,lift_base]; rfl
    · intro i
      rw [MonoidHom.comp_apply,right,lift_letter,splitMap,lift_letter]; rfl
  have b : (join D H).comp (splitMap D H) = MonoidHom.id _ := by
    apply StageModel.unique
    · rintro ⟨d,k⟩
      rw [MonoidHom.comp_apply,splitMap,lift_base]
      exact base D H d k
    · intro i
      rw [MonoidHom.comp_apply,splitMap,lift_letter]
      exact generator D H i
  constructor
  · apply Function.LeftInverse.injective (g := splitMap D H)
    rintro ⟨d,x⟩
    change splitMap D H (left D H d * right D H x) = _
    rw [map_mul,← MonoidHom.comp_apply _ (right D H),a,left,MonoidHom.comp_apply,
      splitMap,lift_base]
    change (d,inr (1 : K)) * (1,x) = _
    simp
  · exact Function.RightInverse.surjective (g := splitMap D H)
      (fun x => DFunLike.congr_fun b x)

def equiv : D × Stage H ≃* Big D H := MulEquiv.ofBijective _ (bijective D H)

end
end Microstates.StageProduct
