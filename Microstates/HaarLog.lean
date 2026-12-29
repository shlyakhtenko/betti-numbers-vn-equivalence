import Microstates.ArgClosed
import Microstates.ShiftRange
import Microstates.RegularAutomorphism

namespace Microstates.HaarLog
open Complementation CStarAbsorption CanonicalTrace NielsenShear NormedSpace
noncomputable section
variable {D : Type*} [Group D]
local notation "H" => GroupHilbert D
local instance (V : VonNeumannAlgebra H) : IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) :=
  vonNeumann_norm_isClosed V

theorem logarithm (g : D) (hg : Function.Injective (fun n : ℕ => g^n))
    (f : D ≃* D) (hf : f g = g⁻¹)
    (W : VonNeumannAlgebra H) (hw : leftRegularOperator g ∈ W) :
    ∃ X : (groupVonNeumannAlgebra D).toStarSubalgebra,
      X.val ∈ W ∧ groupVectorFunctional X.val = 0 ∧ star X = -X ∧
        exp X = (regular D g).val := by
  let u : unitary (H →L[ℂ] H) := ⟨leftRegularOperator g,leftRegularOperator_unitary g⟩
  obtain ⟨e,he⟩ := RegularAutomorphism.implement f
  have h1 : e (groupDelta 1) = groupDelta 1 := by rw [he,map_one]
  have hu : e.conjStarAlgEquiv (u.val) = star (u.val) := by
    rw [show u.val = leftRegularOperator g from rfl,RegularAutomorphism.intertwine f e he,
      hf,← leftRegularOperator_adjoint]
    rfl
  obtain ⟨X,hX,ht,hs,hx⟩ := ArgClosed.realize (groupVonNeumannAlgebra D) W u
    (leftRegularOperator_mem_groupVonNeumann g) hw (ShiftRange.dense g hg)
    (groupDelta 1) e h1 hu
  exact ⟨X,hX,ht,hs,Subtype.ext hx⟩

def invert : Joint D →* Joint D :=
  Monoid.Coprod.lift Monoid.Coprod.inl (FreeGroup.lift (fun j => (fresh j)⁻¹))

theorem on_fresh (j : Fin 3) : invert (fresh j : Joint D) = (fresh j)⁻¹ := by
  rw [invert,fresh,Monoid.Coprod.lift_apply_inr,FreeGroup.lift_apply_of]
  rfl

theorem twice : (invert (D := D)).comp invert = MonoidHom.id _ := by
  apply Monoid.Coprod.hom_ext
  · rfl
  apply FreeGroup.ext_hom
  intro i
  change invert (invert (fresh i : Joint D)) = fresh i
  rw [on_fresh,map_inv,on_fresh,inv_inv]

def inversion : Joint D ≃* Joint D where
  toFun := invert
  invFun := invert
  left_inv g := DFunLike.congr_fun twice g
  right_inv g := DFunLike.congr_fun twice g
  map_mul' := map_mul _

end
end Microstates.HaarLog
