import Microstates.JacobianTuple

namespace Microstates.JacobianBounds
open JacobianSecant JacobianTuple
open scoped ComplexOrder
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {n m : ℕ}
    (P : Fin m → Expr n) (X S : Fin n → A)

omit [PartialOrder A] [StarOrderedRing A] in
theorem affine (i : Fin n) : ContDiff ℂ 1 (fun z : ℂ => (X + z • S) i) := by
  simp only [Pi.add_apply,Pi.smul_apply]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

theorem perturb :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖matrix φ ht P X X - matrix φ ht P (X + (t:ℂ) • S) (X + (t:ℂ) • S)‖ ≤ L*t := by
  simpa using lip (JacobianTuple.smooth φ ht P (affine X S) (affine X S))

theorem remainder :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖matrix φ ht P (X + (t:ℂ) • S) (X + (t:ℂ) • S) (lift φ S) -
        matrix φ ht P (X + (t:ℂ) • S) X (lift φ S)‖ ≤ M*t := by
  obtain ⟨L,hL,hl⟩ := perturb φ ht P X S
  have hs : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖matrix φ ht P X X - matrix φ ht P (X + (t:ℂ) • S) X‖ ≤ K*t := by
    simpa using lip (JacobianTuple.smooth φ ht P (y := fun _ => X) (affine X S)
      (fun _ => contDiff_const))
  obtain ⟨K,hK,hk⟩ := hs
  refine ⟨(L+K)*‖lift φ S‖,by positivity,fun t ht0 ht1 => ?_⟩
  rw [← ContinuousLinearMap.sub_apply]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  have he := (norm_sub_le_norm_sub_add_norm_sub _ (matrix φ ht P X X) _).trans
    (add_le_add ((norm_sub_rev _ _).trans_le (hl t ht0 ht1)) (hk t ht0 ht1))
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq (by ring)

theorem quotient (hP : ∀ i, eval X (P i) = 0) {t : ℂ} (hn : t ≠ 0) :
    matrix φ ht P (X + t • S) X (lift φ S) =
      t⁻¹ • lift φ (fun i => eval (X + t • S) (P i)) := by
  have h := JacobianTuple.difference φ ht P (X+t • S) X
  rw [shift,map_smul] at h
  simp only [hP,sub_zero] at h
  rw [← h,inv_smul_smul₀ hn]

end
end Microstates.JacobianBounds
