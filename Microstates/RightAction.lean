import Microstates.TracialAction

namespace Microstates.RightAction
open scoped ComplexOrder InnerProductSpace
open TracialAction UniformSpace
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, φ (a*b) = φ (b*a))

theorem induction {p : φ.GNS → Prop} (hp : IsClosed {x | p x})
    (h : ∀ a, p (embed φ a)) (x : φ.GNS) : p x :=
  Completion.induction_on x hp (fun a => h (φ.ofPreGNS a))

theorem induction₂ {p : φ.GNS → φ.GNS → Prop}
    (hp : IsClosed {x : φ.GNS × φ.GNS | p x.1 x.2})
    (h : ∀ a b, p (embed φ a) (embed φ b)) (x y : φ.GNS) : p x y :=
  Completion.induction_on₂ x y hp (fun a b => h (φ.ofPreGNS a) (φ.ofPreGNS b))

def op (htr : ∀ a b, φ (a*b) = φ (b*a)) (a : A) : φ.GNS →L[ℂ] φ.GNS where
  toFun := right φ a
  cont := continuous_right φ a
  map_add' := by
    refine induction₂ φ ?_ ?_
    · exact isClosed_eq ((continuous_right φ a).comp (continuous_fst.add continuous_snd))
        (((continuous_right φ a).comp continuous_fst).add ((continuous_right φ a).comp continuous_snd))
    · intro b c
      rw [← map_add, right_embed φ htr, right_embed φ htr, right_embed φ htr, add_mul, map_add]
  map_smul' := by
    intro z
    refine induction φ ?_ ?_
    · exact isClosed_eq ((continuous_right φ a).comp (continuous_const.smul continuous_id))
        (continuous_const.smul (continuous_right φ a))
    · intro b
      rw [← map_smul, right_embed φ htr, right_embed φ htr, smul_mul_assoc, map_smul]
      rfl

theorem op_embed (a b : A) : op φ htr a (embed φ b) = embed φ (b*a) :=
  right_embed φ htr b a

theorem inner_embed (a b : A) : ⟪embed φ a, embed φ b⟫_ℂ = φ (star a * b) := by
  change ⟪(φ.toPreGNS a : φ.GNS), (φ.toPreGNS b : φ.GNS)⟫_ℂ = _
  rw [Completion.inner_coe]
  rfl

theorem star_op (a : A) : star (op φ htr a) = op φ htr (star a) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  refine induction₂ φ ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro b c
    rw [op_embed, op_embed, inner_embed, inner_embed, star_mul, star_star, mul_assoc, htr a,
      mul_assoc]

theorem commute (a b : A) (x : φ.GNS) :
    op φ htr b (φ.gnsStarAlgHom a x) = φ.gnsStarAlgHom a (op φ htr b x) := by
  revert x
  refine induction φ ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro c
    rw [left, op_embed, op_embed, left, mul_assoc]

theorem op_mul (a b : A) : op φ htr (a*b) = op φ htr b * op φ htr a := by
  apply ContinuousLinearMap.ext
  refine induction φ ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro c
    rw [ContinuousLinearMap.mul_apply, op_embed, op_embed, op_embed, mul_assoc]

end
end Microstates.RightAction
