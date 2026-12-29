import Microstates.FoxSpectral
import Microstates.CartesianTuple

namespace Microstates.GroupLetters
open JacobianSecant JacobianAction PositiveRelators CartesianTuple TracialAction
open scoped ComplexOrder
noncomputable section
variable {G A : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {m : ℕ}
    (q : FreeGroup (Fin m) →* G) (u : G →* A)

def letter (m : ℕ) : Fin (m+m) → Expr (m+m) :=
  Fin.append (fun i => .add (.atom (Fin.castAdd m i)) (.mul (.scalar Complex.I) (.atom (Fin.natAdd m i))))
    (fun i => .add (.atom (Fin.castAdd m i)) (.mul (.scalar (-Complex.I)) (.atom (Fin.natAdd m i))))

def cart := tuple (fun i => u (q (FreeGroup.of i)))

def signed {H : Type*} [AddCommGroup H] [Module ℂ H] (v : Fin (m+m) → H) : Fin (m+m) → H :=
  Fin.append (fun i => v (Fin.castAdd m i) + Complex.I • v (Fin.natAdd m i))
    (fun i => v (Fin.castAdd m i) + (-Complex.I) • v (Fin.natAdd m i))

omit [PartialOrder A] [StarOrderedRing A] in
theorem evaluate (hu : ∀ g, star (u g) = u g⁻¹) (i : Fin (m+m)) :
    eval (cart q u) (letter m i) = u (doubled q (FreeGroup.of i)) := by
  cases i using Fin.addCases with
  | left j =>
    simp only [letter,Fin.append_left,eval,smul_mul_assoc,one_mul,first,cart,tuple]
    exact VelocityPair.recover _ _ j
  | right j =>
    simp only [letter,Fin.append_right,eval,smul_mul_assoc,one_mul,second,cart,tuple]
    rw [← hu,neg_smul]
    have h := VelocityPair.recover (fun i => u (q (FreeGroup.of i)))
      (fun i => star (u (q (FreeGroup.of i)))) j
    rw [VelocityPair.parts,Fin.append_left] at h ⊢
    change (1/2:ℂ) • (_ + _) + -_ = _
    rw [show Complex.I • _ = _ from (eq_sub_of_add_eq' h)]
    module

theorem scalar (a : ℂ) (v : φ.GNS) : L φ (a • (1:A)) v = a • v := by
  change φ.gnsStarAlgHom (a • (1:A)) v = _
  rw [map_smul,map_one,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]

theorem derivative (X : Fin (m+m) → A) (v : Vec φ (m+m)) (i : Fin (m+m)) :
    JacobianSecant.diff φ ht X X (letter m i) v = signed v.ofLp i := by
  cases i using Fin.addCases <;>
    simp only [letter,Fin.append_left,Fin.append_right,JacobianSecant.diff,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,eval,scalar,
      ContinuousLinearMap.zero_apply,map_zero,add_zero,signed] <;> rfl

end
end Microstates.GroupLetters
