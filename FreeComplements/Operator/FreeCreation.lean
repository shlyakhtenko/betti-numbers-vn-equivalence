import FreeComplements.Group.WordGeometry
import FreeComplements.Operator.CoordinateProjection
import FreeComplements.Operator.OrthogonalSum
namespace FreeComplements
open Complementation
variable {I : Type*} [DecidableEq I]

/-- Actual free-group elements whose reduced word starts with a specified signed letter. -/
def signedHeadSet (a : I × Bool) : Set (FreeGroup I) :=
  {g | g.toWord.head? = some a}

omit [DecidableEq I] in
/-- A reduced word cannot begin with an inverse pair. -/
theorem reduced_cons_head_ne_flip (a : I × Bool) (L : List (I × Bool))
    (hL : FreeGroup.IsReduced (a :: L)) : L.head? ≠ some (a.1, !a.2) := by
  cases L with
  | nil => simp
  | cons b L =>
    simp only [List.head?_cons]
    intro hb
    have he := Option.some.inj hb
    subst b
    have hr := (List.isChain_cons_cons.mp hL).1 rfl
    cases hs : a.2 <;> simp [hs] at hr

/-- Prefix reduction has the prescribed head exactly when no initial cancellation occurs. -/
theorem reduce_cons_head_iff (a : I × Bool) (L : List (I × Bool))
    (hL : FreeGroup.IsReduced L) :
    (FreeGroup.reduce (a :: L)).head? = some a ↔ L.head? ≠ some (a.1, !a.2) := by
  rw [FreeGroup.reduce.cons, hL.reduce_eq]
  cases L with
  | nil => simp
  | cons b L =>
    by_cases hc : a.1 = b.1 ∧ a.2 = !b.2
    · have hb : b = (a.1, !a.2) := by
        apply Prod.ext
        · exact hc.1.symm
        · simpa only [Bool.not_not] using (congrArg Bool.not hc.2).symm
      subst b
      simpa using (reduced_cons_head_ne_flip (a.1, !a.2) L hL)
    · have hb : b ≠ (a.1, !a.2) := by
        intro he
        apply hc
        simp [he]
      simp [hc, hb]

/-- Signed-head membership under actual group multiplication by a letter. -/
theorem signedHeadSet_mul_letter_iff (a : I × Bool) (g : FreeGroup I) :
    FreeGroup.mk [a] * g ∈ signedHeadSet a ↔ g ∉ signedHeadSet (a.1, !a.2) := by
  change (FreeGroup.mk [a] * g).toWord.head? = some a ↔
    g.toWord.head? ≠ some (a.1, !a.2)
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
  exact reduce_cons_head_iff a g.toWord FreeGroup.isReduced_toWord

/-- Different signed heads give disjoint sets of group elements. -/
theorem signedHeadSet_disjoint {a b : I × Bool} (hab : a ≠ b) :
    Disjoint (signedHeadSet a) (signedHeadSet b) := by
  apply Set.disjoint_left.mpr
  intro g ha hb
  apply hab
  exact Option.some.inj (ha.symm.trans hb)

omit [DecidableEq I] in
/-- The inverse of a singleton word flips its sign. -/
theorem singleton_letter_inv (a : I × Bool) :
    (FreeGroup.mk [a])⁻¹ = FreeGroup.mk [(a.1, !a.2)] := by
  simp [FreeGroup.inv_mk, FreeGroup.invRev]

/-- The concrete signed-letter creation operator in the regular representation. -/
noncomputable def freeCreation (a : I × Bool) :
    GroupHilbert (FreeGroup I) →L[ℂ] GroupHilbert (FreeGroup I) :=
  coordinateProjection (signedHeadSet a) * leftRegularOperator (FreeGroup.mk [a])

/-- The concrete creation operator is a contraction. -/
theorem freeCreation_norm_le (a : I × Bool) : ‖freeCreation a‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro ξ
  change ‖coordinateMask (signedHeadSet a) (leftRegular (FreeGroup.mk [a]) ξ)‖ ≤ 1 * ‖ξ‖
  simpa only [one_mul, LinearIsometryEquiv.norm_map] using
    coordinateMask_norm_le (signedHeadSet a) (leftRegular (FreeGroup.mk [a]) ξ)

/-- Creation operators for different signed letters have orthogonal ranges. -/
theorem freeCreation_star_mul_eq_zero {a b : I × Bool} (hab : a ≠ b) :
    star (freeCreation a) * freeCreation b = 0 := by
  simp only [freeCreation, star_mul, coordinateProjection_star, mul_assoc]
  rw [← mul_assoc (coordinateProjection (signedHeadSet a))
    (coordinateProjection (signedHeadSet b)),
    coordinateProjection_mul_of_disjoint (signedHeadSet_disjoint hab), zero_mul, mul_zero]

/-- The inverse-letter translate detects the complementary head set. -/
theorem signedHeadSet_inv_mul_iff (a : I × Bool) (g : FreeGroup I) :
    (FreeGroup.mk [a])⁻¹ * g ∈ signedHeadSet (a.1, !a.2) ↔ g ∉ signedHeadSet a := by
  simpa only [singleton_letter_inv, Bool.not_not, Prod.mk.eta] using
    signedHeadSet_mul_letter_iff (a.1, !a.2) g

/-- Exact adjoint formula for creation with the inverse letter. -/
theorem freeCreation_flip_star (a : I × Bool) :
    star (freeCreation (a.1, !a.2)) =
      leftRegularOperator (FreeGroup.mk [a]) * coordinateProjection (signedHeadSet (a.1, !a.2)) := by
  rw [freeCreation, star_mul, coordinateProjection_star, ContinuousLinearMap.star_eq_adjoint,
    leftRegularOperator_adjoint, singleton_letter_inv]
  simp only [Bool.not_not, Prod.mk.eta]

/-- A regular letter is the sum of creation and inverse-letter creation adjoint. -/
theorem leftRegular_eq_creation_add (a : I × Bool) :
    leftRegularOperator (FreeGroup.mk [a]) = freeCreation a + star (freeCreation (a.1, !a.2)) := by
  rw [freeCreation_flip_star]
  apply ContinuousLinearMap.ext
  intro ξ
  apply lp.ext
  funext g
  change leftRegular (FreeGroup.mk [a]) ξ g =
    coordinateProjection (signedHeadSet a) (leftRegular (FreeGroup.mk [a]) ξ) g +
      leftRegular (FreeGroup.mk [a]) (coordinateProjection (signedHeadSet (a.1, !a.2)) ξ) g
  simp only [coordinateProjection_apply, leftRegular_apply]
  simp only [Set.indicator]
  by_cases hg : g ∈ signedHeadSet a
  · have hn : (FreeGroup.mk [a])⁻¹ * g ∉ signedHeadSet (a.1, !a.2) :=
      fun h => (signedHeadSet_inv_mul_iff a g).mp h hg
    simp only [if_pos hg, if_neg hn, add_zero]
  · have hn := (signedHeadSet_inv_mul_iff a g).mpr hg
    simp only [if_neg hg, if_pos hn, zero_add]

omit [DecidableEq I] in
/-- The actual regular generators satisfy the length-one operator norm bound. -/
theorem free_generator_sum_norm_le (s : Finset I) :
    ‖∑ i ∈ s, leftRegularOperator (FreeGroup.of i)‖ ≤ 2 * Real.sqrt s.card := by
  classical
  have he : (∑ i ∈ s, leftRegularOperator (FreeGroup.of i)) =
      ∑ i ∈ s, (freeCreation (i, true) + star (freeCreation (i, false))) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact leftRegular_eq_creation_add (i, true)
  rw [he]
  apply creation_adjoint_sum_norm_le
  · intro i hi j hj hij
    apply freeCreation_star_mul_eq_zero
    exact fun h => hij (congrArg Prod.fst h)
  · exact fun i hi j hj hij => freeCreation_star_mul_eq_zero
      (fun h => hij (congrArg Prod.fst h))
  · exact fun i _ => freeCreation_norm_le (i, true)
  · exact fun i _ => freeCreation_norm_le (i, false)
end FreeComplements
