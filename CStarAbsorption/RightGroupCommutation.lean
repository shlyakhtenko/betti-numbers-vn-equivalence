import CStarAbsorption.RightModel

/-! # Commutation of the left and right group representations -/

namespace CStarAbsorption

open Complementation

theorem reflectWord_append {G : Type*} [Group G] (a b : G) (t : List G) :
    reflectWord (a, t ++ [b]) = (b⁻¹, t.reverse.map Inv.inv ++ [a⁻¹]) := by
  apply wordList_injective G
  rw [wordList_reflectWord]
  simp [wordList, List.reverse_cons, List.map_append]

theorem listRight_delta_singleton {G : Type*} [Group G] (g a : G) :
    listRight G g (groupDelta (a, [])) = groupDelta (a * g⁻¹, []) := by
  simp only [listRight, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    reflection_symm_delta, reflectWord_singleton, listLeft_delta, reflection_delta,
    mul_inv_rev, inv_inv]

theorem listRight_delta_append {G : Type*} [Group G] (g a b : G) (t : List G) :
    listRight G g (groupDelta (a, t ++ [b])) = groupDelta (a, t ++ [b * g⁻¹]) := by
  simp only [listRight, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    reflection_symm_delta, reflectWord_append, listLeft_delta, reflection_delta,
    inv_inv, mul_inv_rev]
  simp [List.map_reverse, List.map_map]

theorem listLeft_listRight_commute {G : Type*} [Group G] (g h : G) :
    listLeft G g * listRight G h = listRight G h * listLeft G g := by
  apply listOperator_ext
  rintro ⟨a, t⟩
  induction t using List.reverseRecOn with
  | nil => simp only [ContinuousLinearMap.mul_apply, listLeft_delta,
      listRight_delta_singleton, mul_assoc]
  | append_singleton t b ih =>
    simp only [ContinuousLinearMap.mul_apply, listLeft_delta, listRight_delta_append]

theorem reflection_symm_apply {G : Type*} [Group G] (ξ : ListHilbert G) :
    (reflection G).symm ξ = reflection G ξ := by
  have h : (reflection G).symm.toLinearIsometry.toContinuousLinearMap =
      (reflection G).toLinearIsometry.toContinuousLinearMap := by
    apply listOperator_ext
    intro w
    exact (reflection_symm_delta w).trans (reflection_delta w).symm
  exact DFunLike.congr_fun h ξ

theorem reflection_apply_apply {G : Type*} [Group G] (ξ : ListHilbert G) :
    reflection G (reflection G ξ) = ξ := by
  rw [← reflection_symm_apply ξ, LinearIsometryEquiv.apply_symm_apply]

theorem reflection_conjugation_involutive {G : Type*} [Group G]
    (x : ListHilbert G →L[ℂ] ListHilbert G) :
    (reflection G).conjStarAlgEquiv ((reflection G).conjStarAlgEquiv x) = x := by
  ext ξ
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    reflection_symm_apply, reflection_apply_apply]

theorem semicircular_listRight_commute {G : Type*} [Group G] (g : G) :
    semicircularOperator G * listRight G g = listRight G g * semicircularOperator G := by
  have h := congrArg (reflection G).conjStarAlgEquiv
    (listLeft_rightSemicircular_commute g)
  rw [rightSemicircular_eq_conjugate, map_mul, map_mul,
    reflection_conjugation_involutive] at h
  exact h.symm

end CStarAbsorption
