import FreeComplements.Operator.FoxInverse

/-! # Exact Fox right inverse and a unit-charge regular cocycle -/
namespace FreeComplements
open Complementation CStarAbsorption
variable {n : ℕ} {g : FreeGroup (Fin n)}

noncomputable def foxInverse (hg : RootFree g) : reducedGroupAlgebra (FreeGroup (Fin n)) :=
  Classical.choose (freeGroup_foxLaplacian_inverse hg)

/-- Both internal inverse equations, projected to actual bounded operators. -/
theorem foxInverse_spec (hg : RootFree g) :
    foxLaplacian g * (foxInverse hg).val = 1 ∧
      (foxInverse hg).val * foxLaplacian g = 1 :=
  Classical.choose_spec (freeGroup_foxLaplacian_inverse hg)

noncomputable def foxRightInverse (hg : RootFree g) :
    GroupHilbert (FreeGroup (Fin n)) →L[ℂ]
      PiLp 2 (fun _ : Fin n => GroupHilbert (FreeGroup (Fin n))) :=
  (foxRow g).adjoint.comp (foxInverse hg).val

/-- The specified adjoint-inverse composition is an exact right inverse. -/
theorem foxRightInverse_right (hg : RootFree g) :
    (foxRow g).comp (foxRightInverse hg) = 1 := by
  change foxLaplacian g * (foxInverse hg).val = 1
  exact (foxInverse_spec hg).1

theorem foxInverse_apply (hg : RootFree g) (ξ : GroupHilbert (FreeGroup (Fin n))) :
    foxLaplacian g ((foxInverse hg).val ξ) = ξ :=
  congrArg (fun T : GroupHilbert (FreeGroup (Fin n)) →L[ℂ] _ => T ξ) (foxInverse_spec hg).1

theorem foxRightInverse_apply (hg : RootFree g) (ξ : GroupHilbert (FreeGroup (Fin n))) :
    foxRow g (foxRightInverse hg ξ) = ξ :=
  congrArg (fun T : GroupHilbert (FreeGroup (Fin n)) →L[ℂ] _ => T ξ) (foxRightInverse_right hg)

noncomputable def foxUnitCharge (hg : RootFree g) :
    PiLp 2 (fun _ : Fin n => GroupHilbert (FreeGroup (Fin n))) :=
  foxRightInverse hg (groupDelta 1)

/-- The actual regular cocycle has exactly unit charge at the root-free element. -/
theorem foxUnitCharge_value (hg : RootFree g) :
    regularCocycle (fun i => foxUnitCharge hg i) g = groupDelta 1 := by
  rw [← foxRow_apply]
  exact foxRightInverse_apply hg (groupDelta 1)

/-- The real-part energy identity for an arbitrary vector. -/
theorem foxRightInverse_energy (hg : RootFree g) (ξ : GroupHilbert (FreeGroup (Fin n))) :
    ‖foxRightInverse hg ξ‖ ^ 2 = RCLike.re (inner ℂ ξ ((foxInverse hg).val ξ)) := by
  simpa only [foxRightInverse, ContinuousLinearMap.comp_apply, foxInverse_apply] using
    (foxLaplacian_re_inner g ((foxInverse hg).val ξ)).symm

/-- The Fox gap controls the norm of the specified right inverse. -/
theorem foxRightInverse_scaled_norm_le (hg : RootFree g)
    (ξ : GroupHilbert (FreeGroup (Fin n))) :
    generalFoxGap g * ‖foxRightInverse hg ξ‖ ≤ ‖ξ‖ := by
  have hgap := (freeGroup_fox_gap hg).2 ((foxInverse hg).val ξ)
  change generalFoxGap g * ‖(foxInverse hg).val ξ‖ ≤ ‖foxRightInverse hg ξ‖ at hgap
  have hcs : ‖foxRightInverse hg ξ‖ ^ 2 ≤ ‖ξ‖ * ‖(foxInverse hg).val ξ‖ :=
    (foxRightInverse_energy hg ξ).le.trans (re_inner_le_norm _ _)
  by_cases hs : ‖foxRightInverse hg ξ‖ = 0
  · simpa only [hs, mul_zero] using norm_nonneg ξ
  · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs))).mp
    nlinarith only [mul_le_mul_of_nonneg_left hcs (freeGroup_fox_gap hg).1.le,
      mul_le_mul_of_nonneg_left hgap (norm_nonneg ξ)]

/-- The source reciprocal-gap bound for the delta-vector solution. -/
theorem foxUnitCharge_norm_sq_le (hg : RootFree g) :
    ‖foxUnitCharge hg‖ ^ 2 ≤ (generalFoxGap g ^ 2)⁻¹ := by
  have h : generalFoxGap g * ‖foxUnitCharge hg‖ ≤ 1 := by
    simpa only [foxUnitCharge, groupDelta_norm] using
      foxRightInverse_scaled_norm_le hg (groupDelta 1)
  rw [inv_eq_one_div, le_div_iff₀ (sq_pos_of_pos (freeGroup_fox_gap hg).1)]
  nlinarith only [mul_self_le_mul_self
    (mul_nonneg (freeGroup_fox_gap hg).1.le (norm_nonneg (foxUnitCharge hg))) h]

/-- The exact complex inner-product identity, before taking real parts. -/
theorem foxRightInverse_inner (hg : RootFree g)
    (ξ η : GroupHilbert (FreeGroup (Fin n))) :
    inner ℂ (foxRightInverse hg ξ) (foxRightInverse hg η) =
      inner ℂ ξ ((foxInverse hg).val η) := by
  exact ((foxRow g).adjoint_inner_right (foxRightInverse hg ξ) ((foxInverse hg).val η)).trans
    (congrArg (fun v => inner ℂ v ((foxInverse hg).val η)) (foxRightInverse_apply hg ξ))

/-- The energy is exactly the canonical trace of the internal inverse. -/
theorem foxUnitCharge_trace (hg : RootFree g) :
    (‖foxUnitCharge hg‖ : ℂ) ^ 2 =
      canonicalTrace (FreeGroup (Fin n)) (foxInverse hg) := by
  simpa only [foxUnitCharge, canonicalTrace_apply, groupVectorFunctional,
    inner_self_eq_norm_sq_to_K] using foxRightInverse_inner hg (groupDelta 1) (groupDelta 1)

/-- A concrete complex regular cocycle with exact unit charge and controlled energy. -/
theorem exists_unitCharge_cocycle (hg : RootFree g) :
    ∃ k : PiLp 2 (fun _ : Fin n => GroupHilbert (FreeGroup (Fin n))),
      IsRegularCocycle (regularCocycle (fun i => k i)) ∧
      regularCocycle (fun i => k i) g = groupDelta 1 ∧
      ‖k‖ ^ 2 ≤ (generalFoxGap g ^ 2)⁻¹ := by
  exact ⟨foxUnitCharge hg, regularCocycle_isCocycle _, foxUnitCharge_value hg,
    foxUnitCharge_norm_sq_le hg⟩
end FreeComplements
