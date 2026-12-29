import FreeComplements.Operator.KernelCoordinateCompression

/-! # Positive contractive coordinate compression and the deleted-column adjoint -/

namespace FreeComplements
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem projectionCompression_nonneg (P : E →L[ℂ] E) (e : H →L[ℂ] E)
    (hs : P.adjoint = P) (hi : P.comp P = P) : 0 ≤ projectionCompression P e := by
  rw [projectionCompression_eq_gram P e hs hi]
  exact (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self _)

theorem selfAdjoint_projection_norm_le (P : E →L[ℂ] E)
    (hs : P.adjoint = P) (hi : P.comp P = P) : ‖P‖ ≤ 1 := by
  exact IsStarProjection.norm_le P ⟨hi, hs⟩

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem coordinateEmbedding_norm_le (j : J) :
    ‖(coordinateEmbedding j : H →L[ℂ] PiLp 2 (fun _ : J => H))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp only [coordinateEmbedding_apply, PiLp.norm_single, one_mul, le_refl]

theorem projectionCoordinateCompression_norm_le
    (P : PiLp 2 (fun _ : J => H) →L[ℂ] PiLp 2 (fun _ : J => H))
    (hs : P.adjoint = P) (hi : P.comp P = P) (j : J) :
    ‖projectionCompression P (coordinateEmbedding j)‖ ≤ 1 := by
  have hp := selfAdjoint_projection_norm_le P hs hi
  have he := coordinateEmbedding_norm_le (H := H) j
  have hea : ‖(coordinateEmbedding j : H →L[ℂ] PiLp 2 (fun _ : J => H)).adjoint‖ ≤ 1 := by
    simpa using he
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ hea (norm_nonneg _)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_one₀ hp (norm_nonneg _) he)))

noncomputable def coordinateDeletion (j : J) :
    PiLp 2 (fun _ : J => H) →L[ℂ] PiLp 2 (fun _ : {i : J // i ≠ j} => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : {i : J // i ≠ j} => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => PiLp.proj 2 (fun _ : J => H) i.val))

omit [CompleteSpace H] [Fintype J] [DecidableEq J] in
theorem coordinateDeletion_apply (j : J) (v : PiLp 2 (fun _ : J => H))
    (i : {i : J // i ≠ j}) : coordinateDeletion j v i = v i.val := rfl

theorem hilbert_single_inner (j : J) (x : H) (v : PiLp 2 (fun _ : J => H)) :
    inner ℂ (PiLp.single 2 j x) v = inner ℂ x (v j) := by
  rw [← coordinateEmbedding_apply]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem coordinateDeletion_adjoint_single (j : J) (i : {i : J // i ≠ j}) (x : H) :
    (coordinateDeletion (H := H) j).adjoint (PiLp.single 2 i x) =
      PiLp.single 2 i.val x := by
  apply ext_inner_right ℂ
  intro v
  simp only [ContinuousLinearMap.adjoint_inner_left, hilbert_single_inner, coordinateDeletion_apply]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

noncomputable def deletedColumnRow (R : PiLp 2 (fun _ : J => H) →L[ℂ] F) (j : J) :
    PiLp 2 (fun _ : {i : J // i ≠ j} => H) →L[ℂ] F :=
  R.comp (coordinateDeletion j).adjoint

omit [CompleteSpace F] in
theorem deletedColumnRow_single (R : PiLp 2 (fun _ : J => H) →L[ℂ] F)
    (j : J) (i : {i : J // i ≠ j}) (x : H) :
    deletedColumnRow R j (PiLp.single 2 i x) = R (PiLp.single 2 i.val x) := by
  simp only [deletedColumnRow, ContinuousLinearMap.comp_apply, coordinateDeletion_adjoint_single]

theorem deletedColumnRow_adjoint_apply (R : PiLp 2 (fun _ : J => H) →L[ℂ] F)
    (j : J) (ω : F) (i : {i : J // i ≠ j}) :
    (deletedColumnRow R j).adjoint ω i = deletedAdjointCoordinates R j ω i := by
  simp only [deletedColumnRow, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply,
    coordinateDeletion_apply, deletedAdjointCoordinates]

theorem deletedColumnRow_adjoint_injective_iff
    (R : PiLp 2 (fun _ : J => H) →L[ℂ] F) (j : J) :
    Function.Injective (deletedColumnRow R j).adjoint ↔
      Function.Injective (deletedAdjointCoordinates R j) := by
  constructor
  · intro h x y hxy
    apply h
    apply PiLp.ext
    intro i
    simpa only [deletedColumnRow_adjoint_apply] using congrFun hxy i
  · intro h x y hxy
    apply h
    funext i
    simpa only [deletedColumnRow_adjoint_apply] using
      congrArg (fun v : PiLp 2 (fun _ : {i : J // i ≠ j} => H) => v i) hxy

theorem coordinateCompression_apply
    (P : PiLp 2 (fun _ : J => H) →L[ℂ] PiLp 2 (fun _ : J => H)) (j : J) (x : H) :
    projectionCompression P (coordinateEmbedding j) x = P (PiLp.single 2 j x) j := by
  simp only [projectionCompression, ContinuousLinearMap.comp_apply]
  rw [coordinateEmbedding_apply]
  simp only [coordinateEmbedding, ContinuousLinearMap.adjoint_adjoint, PiLp.proj_apply]

theorem rowKernelCoordinate_full
    (R : PiLp 2 (fun _ : J => H) →L[ℂ] F) (B : F →L[ℂ] F) (j : J)
    (hRB : (R.comp R.adjoint).comp B = 1)
    (hdel : Function.Injective (deletedColumnRow R j).adjoint) :
    0 ≤ projectionCompression (rowKernelProjection R B) (coordinateEmbedding j) ∧
      ‖projectionCompression (rowKernelProjection R B) (coordinateEmbedding j)‖ ≤ 1 ∧
      Function.Injective
        (projectionCompression (rowKernelProjection R B) (coordinateEmbedding j)) ∧
      DenseRange ((PiLp.proj 2 (fun _ : J => H) j).comp (rowKernelProjection R B)) := by
  have hs := rowKernelProjection_adjoint R B hRB
  have hi := rowKernelProjection_idempotent R B hRB
  have hd := (deletedColumnRow_adjoint_injective_iff R j).mp hdel
  exact ⟨projectionCompression_nonneg _ _ hs hi,
    projectionCoordinateCompression_norm_le _ hs hi j,
    rowKernelCoordinate_injective R B j hRB hd, rowKernelCoordinate_denseRange R B j hRB hd⟩

theorem exists_invertible_rowKernelCoordinate_full
    (R : PiLp 2 (fun _ : J => H) →L[ℂ] F) (j : J)
    (hR : IsUnit (R.comp R.adjoint))
    (hdel : Function.Injective (deletedColumnRow R j).adjoint) :
    ∃ B : F →L[ℂ] F, (R.comp R.adjoint).comp B = 1 ∧
      B.comp (R.comp R.adjoint) = 1 ∧
      0 ≤ projectionCompression (rowKernelProjection R B) (coordinateEmbedding j) ∧
      ‖projectionCompression (rowKernelProjection R B) (coordinateEmbedding j)‖ ≤ 1 ∧
      Function.Injective
        (projectionCompression (rowKernelProjection R B) (coordinateEmbedding j)) ∧
      DenseRange ((PiLp.proj 2 (fun _ : J => H) j).comp (rowKernelProjection R B)) := by
  obtain ⟨B, hB, hB'⟩ := isUnit_iff_exists.mp hR
  exact ⟨B, hB, hB', rowKernelCoordinate_full R B j hB hdel⟩

end FreeComplements
