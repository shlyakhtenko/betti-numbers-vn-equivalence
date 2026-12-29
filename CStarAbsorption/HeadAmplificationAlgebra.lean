import CStarAbsorption.HeadAmplification

/-! Algebra and adjoint laws for the bounded head amplification. -/
namespace CStarAbsorption
open Complementation

theorem tailSlice_headAmplification {G : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ : ListHilbert G) (t : List G) :
    tailSlice (headAmplification T ξ) t = T (tailSlice ξ t) := rfl

theorem headAmplification_mul {G : Type*}
    (T R : GroupHilbert G →L[ℂ] GroupHilbert G) :
    headAmplification (T * R) = headAmplification T * headAmplification R := by
  ext ξ w
  simp only [ContinuousLinearMap.mul_apply, headAmplification_apply,
    tailSlice_headAmplification]

theorem inner_eq_tail_sum {G : Type*} (ξ η : ListHilbert G) :
    inner ℂ ξ η = ∑' t, inner ℂ (tailSlice ξ t) (tailSlice η t) := by
  simp only [lp.inner_eq_tsum, tailSlice_apply]
  exact ((Equiv.prodComm (List G) G).tsum_eq
    (fun w => inner ℂ (ξ w) (η w))).symm.trans (lp.summable_inner ξ η).prod_symm.tsum_prod

theorem headAmplification_star {G : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    headAmplification (star T) = star (headAmplification T) := by
  rw [ContinuousLinearMap.star_eq_adjoint (headAmplification T),
    ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  simp only [inner_eq_tail_sum, tailSlice_headAmplification,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem headAmplification_one (G : Type*) :
    headAmplification (1 : GroupHilbert G →L[ℂ] GroupHilbert G) = 1 := by
  ext ξ w
  rfl

theorem headAmplification_add {G : Type*}
    (T R : GroupHilbert G →L[ℂ] GroupHilbert G) :
    headAmplification (T + R) = headAmplification T + headAmplification R := by
  ext ξ w
  rfl

noncomputable def headAmplificationHom (G : Type*) :
    (GroupHilbert G →L[ℂ] GroupHilbert G) →⋆ₐ[ℂ] (ListHilbert G →L[ℂ] ListHilbert G) where
  toFun := headAmplification
  map_zero' := by ext ξ w; rfl
  map_one' := headAmplification_one G
  map_add' := headAmplification_add
  map_mul' := headAmplification_mul
  commutes' c := by ext ξ w; rfl
  map_star' := headAmplification_star

theorem headAmplification_leftRegular {G : Type*} [Group G] (g : G) :
    headAmplification (leftRegularOperator g) = listLeft G g := by
  ext ξ w
  rfl

end CStarAbsorption
