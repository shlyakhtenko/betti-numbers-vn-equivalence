import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Tactic.Abel

/-!
# Finite joins of commuting projections in Lemma 2.6

The projection p is included in the join from the outset. The argument therefore
does not require the finite set of translates to contain the identity translation.
Neither D nor R needs to commute with the translates.
-/

namespace Microstates.JoinBound

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p D R : H →L[ℂ] H} (q : I → H →L[ℂ] H) (Y : Finset I)

/-- Construct the complement of the join by successively multiplying by the complementary
projections. Adding the i-th translate costs at most (1-p) qᵢ in operator order. -/
theorem complement {A : Type*} [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A]
    {p : A} (q : I → A) (Y : Finset I)
    (hp : IsStarProjection p) (hq : ∀ i, IsStarProjection (q i))
    (hpq : ∀ i, Commute p (q i)) (hqq : ∀ i j, Commute (q i) (q j)) :
    ∃ E : A, IsStarProjection E ∧ E ≤ 1 - p ∧ (∀ i, Commute E (q i)) ∧
      (∀ i ∈ Y, q i * E = 0) ∧ 1 - E ≤ p + ∑ i ∈ Y, (1 - p) * q i := by
  classical
  have hc (i : I) : Commute (1 - p) (q i) := (Commute.one_left _).sub_left (hpq i)
  induction Y using Finset.induction_on with
  | empty =>
    refine ⟨1 - p, hp.one_sub, le_rfl, hc, by simp, ?_⟩
    simp
  | @insert a Y ha ih =>
    obtain ⟨E, hE, he, heq, hz, hb⟩ := ih
    have hEa := hE.mul (hq a).one_sub ((Commute.one_right E).sub_right (heq a))
    have hle : E * (1 - q a) ≤ E := by
      apply sub_nonneg.mp
      exact (hEa.sub_of_mul_eq_right hE (by rw [← mul_assoc, hE.isIdempotentElem.eq])).nonneg
    refine ⟨_, hEa, hle.trans he, fun i ↦ (heq i).mul_left
      ((Commute.one_left _).sub_left (hqq a i)), ?_, ?_⟩
    · intro i hi
      rw [← mul_assoc]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [(heq i).symm.eq, mul_assoc, (hq i).mul_one_sub_self, mul_zero]
      · rw [hz i hi, zero_mul]
    · have hcost : E * q a ≤ (1 - p) * q a := by
        have h := (hq a).isSelfAdjoint.conjugate_le_conjugate he
        rwa [(heq a).symm.eq, (hc a).symm.eq, mul_assoc, mul_assoc,
          (hq a).isIdempotentElem.eq] at h
      rw [Finset.sum_insert ha, add_comm ((1 - p) * q a), ← add_assoc]
      have hd : 1 - E * (1 - q a) = (1 - E) + E * q a := by
        rw [mul_sub, mul_one]
        abel
      rw [hd]
      exact add_le_add hb hcost

/-- If the common kernel of the selected projections lies in the kernel of D,
then D is dominated by the stated upper bound for the join. -/
theorem bound (hp : IsStarProjection p) (hq : ∀ i, IsStarProjection (q i))
    (hpq : ∀ i, Commute p (q i)) (hqq : ∀ i j, Commute (q i) (q j))
    (hD : IsStarProjection D) (hker : ∀ x, (∀ i ∈ Y, q i x = 0) → D x = 0) :
    D ≤ p + ∑ i ∈ Y, (1 - p) * q i := by
  obtain ⟨E, hE, _, _, hz, hb⟩ := complement q Y hp hq hpq hqq
  have hDE : D * E = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    exact hker (E x) fun i hi ↦ DFunLike.congr_fun (hz i hi) x
  apply le_trans _ hb
  exact sub_nonneg.mp (hD.sub_of_mul_eq_left hE.one_sub
    (by rw [mul_sub, mul_one, hDE, sub_zero])).nonneg

/-- The compressed operator inequality used before taking the semifinite trace. -/
theorem compressed (hp : IsStarProjection p) (hq : ∀ i, IsStarProjection (q i))
    (hpq : ∀ i, Commute p (q i)) (hqq : ∀ i j, Commute (q i) (q j))
    (hD : IsStarProjection D) (hker : ∀ x, (∀ i ∈ Y, q i x = 0) → D x = 0)
    (hR : IsStarProjection R) (hRD : R * D = D) :
    D - R * p * R ≤ ∑ i ∈ Y, R * ((1 - p) * q i) * R := by
  have hDR : D * R = D := by
    simpa only [star_mul, hD.isSelfAdjoint.star_eq, hR.isSelfAdjoint.star_eq]
      using congrArg star hRD
  have h := hR.isSelfAdjoint.conjugate_le_conjugate (bound q Y hp hq hpq hqq hD hker)
  rw [hRD, hDR, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul] at h
  exact sub_le_iff_le_add'.mpr h

end Microstates.JoinBound
