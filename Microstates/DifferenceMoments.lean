import Microstates.DifferenceGram

namespace Microstates.DifferenceMoments
open Complementation DifferenceSpectrum DifferenceGram PositiveMatrix FunctionalCutoff
open scoped InnerProductSpace
noncomputable section
variable {G : Type} [Group G] {m : ℕ} (q : FreeGroup (Fin m) →* G)
    {A : Type*} [AddCommGroup A] (L : AddMonoid.End A) (φ : A →+ ℂ) (Y : G → A)

theorem recurrence
    (h0 : ∀ h, φ (Y h) = ⟪delta (1 : G),delta h⟫_ℂ)
    (hs : ∀ h, L (Y h) = ∑ i, (Y h + Y h - Y (q (FreeGroup.of i) * h) -
      Y ((q (FreeGroup.of i))⁻¹ * h))) (k : ℕ) (h : G) :
    φ ((L ^ k) (Y h)) = ⟪delta (1 : G),(gram (op (diff q)) ^ k) (delta h)⟫_ℂ := by
  induction k generalizing h with
  | zero => simpa using h0 h
  | succ k ih =>
    rw [pow_succ,pow_succ,ContinuousLinearMap.mul_apply,step]
    change φ ((L ^ k) (L (Y h))) = _
    simp only [hs,map_sum,map_sub,map_add,inner_sum,inner_sub_right,inner_add_right,ih]

theorem moment
    (h0 : ∀ h, φ (Y h) = ⟪delta (1 : G),delta h⟫_ℂ)
    (hs : ∀ h, L (Y h) = ∑ i, (Y h + Y h - Y (q (FreeGroup.of i) * h) -
      Y ((q (FreeGroup.of i))⁻¹ * h))) (k : ℕ) :
    (∫ t, t ^ k ∂FoxSpectral.law (diff q)) = (φ (L^[k] (Y 1))).re := by
  rw [FoxSpectral.law,GramMoments.moment,Fin.sum_univ_one]
  exact congrArg Complex.re (recurrence q L φ Y h0 hs k 1).symm

end
end Microstates.DifferenceMoments
