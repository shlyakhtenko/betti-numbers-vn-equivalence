import Microstates.FreeBlocks
import Microstates.CornerRepresentation

/-! Combine supported representations of free groups at the same projection. -/
namespace Microstates.CombinedRepresentation
open FreeBlocks CornerRepresentation
noncomputable section
variable {A I J : Type} [CStarAlgebra A] {p : A}
    (r : I → Rep (G := FreeGroup J) p)

def lift : FreeGroup (I × J) →* unitary A :=
  FreeGroup.lift (fun a => extend (r a.1) (FreeGroup.of a.2))

theorem row_eq (i : I) (x : FreeGroup J) :
    lift r (row i x) = extend (r i) x := by
  have e : (lift r).comp (row i) = extend (r i) := by
    apply FreeGroup.ext_hom
    intro a
    rw [MonoidHom.comp_apply,row,FreeGroup.map.of,lift,FreeGroup.lift_apply_of]
  exact DFunLike.congr_fun e x

theorem comm (x : FreeGroup (I × J)) : p*(lift r x).val = (lift r x).val*p := by
  induction x using FreeGroup.induction_on with
  | C1 => rw [map_one,Submonoid.coe_one,one_mul,mul_one]
  | of a =>
    rw [lift,FreeGroup.lift_apply_of]; exact commute _ _
  | inv_of a _ =>
    rw [map_inv,lift,FreeGroup.lift_apply_of,← map_inv]
    exact commute _ _
  | mul x y hx hy =>
    rw [map_mul,Submonoid.coe_mul,← mul_assoc,hx,mul_assoc,hy,← mul_assoc]

def combine [Nonempty I] : Rep (G := FreeGroup (I × J)) p where
  val x := (lift r x).val*p
  one := by rw [map_one,Submonoid.coe_one,one_mul]
  mul x y := by
    obtain ⟨i⟩ := ‹Nonempty I›
    rw [map_mul,Submonoid.coe_mul,mul_assoc (lift r x).val p,
      ← mul_assoc p,comm,mul_assoc (lift r y).val,idem (r i),mul_assoc]
  adj x := by
    rw [star_mul,adjoint (r (Classical.choice ‹Nonempty I›)),map_inv]
    simpa only [map_inv] using comm r x⁻¹

theorem onRow [Nonempty I] (i : I) (x : FreeGroup J) :
    (combine r).val (row i x) = (r i).val x := by
  change (lift r (row i x)).val*p = _
  rw [row_eq,cut]

end
end Microstates.CombinedRepresentation
