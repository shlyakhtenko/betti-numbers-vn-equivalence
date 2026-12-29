import FreeComplements.Operator.KernelProjection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Coordinate compression of the actual row-kernel projection -/

namespace FreeComplements
variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def projectionCompression (P : E →L[ℂ] E) (e : H →L[ℂ] E) : H →L[ℂ] H :=
  e.adjoint.comp (P.comp e)

theorem projectionCompression_eq_gram (P : E →L[ℂ] E) (e : H →L[ℂ] E)
    (hs : P.adjoint = P) (hi : P.comp P = P) :
    projectionCompression P e = (P.comp e).adjoint.comp (P.comp e) := by
  simp only [projectionCompression, ContinuousLinearMap.adjoint_comp, hs,
    ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc P P e, hi]

theorem projectionCompression_zero_iff (P : E →L[ℂ] E) (e : H →L[ℂ] E)
    (hs : P.adjoint = P) (hi : P.comp P = P) (x : H) :
    projectionCompression P e x = 0 ↔ P (e x) = 0 := by
  change x ∈ (projectionCompression P e).ker ↔ x ∈ (P.comp e).ker
  rw [projectionCompression_eq_gram P e hs hi,
    ContinuousLinearMap.ker_adjoint_comp_self]

theorem rowKernelCompression_injective
    (R : E →L[ℂ] F) (B : F →L[ℂ] F) (e : H →L[ℂ] E)
    (hRB : (R.comp R.adjoint).comp B = 1) (he : Function.Injective e)
    (htrans : ∀ (ω : F) (x : H), R.adjoint ω = e x → ω = 0) :
    Function.Injective (projectionCompression (rowKernelProjection R B) e) := by
  apply (projectionCompression (rowKernelProjection R B) e).toLinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hz := (projectionCompression_zero_iff _ e
    (rowKernelProjection_adjoint R B hRB) (rowKernelProjection_idempotent R B hRB) x).mp hx
  have hr : R.adjoint (B (R (e x))) = e x := (sub_eq_zero.mp hz).symm
  exact he (by simpa only [htrans _ x hr, map_zero] using hr.symm)

theorem denseRange_of_adjoint_injective (T : E →L[ℂ] H)
    (hT : Function.Injective T.adjoint) : DenseRange T := by
  have hk : T.adjoint.ker = ⊥ := T.adjoint.toLinearMap.ker_eq_bot.mpr hT
  have hc := T.adjoint.orthogonal_ker
  have ht : T.range.topologicalClosure = ⊤ := by
    simpa only [hk, Submodule.bot_orthogonal_eq_top,
      ContinuousLinearMap.adjoint_adjoint] using hc.symm
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr ht

theorem projectionCoordinate_denseRange (P : E →L[ℂ] E) (e : H →L[ℂ] E)
    (hs : P.adjoint = P) (hi : P.comp P = P)
    (hinj : Function.Injective (projectionCompression P e)) :
    DenseRange (e.adjoint.comp P) := by
  have hg : (e.adjoint.comp P).comp (e.adjoint.comp P).adjoint =
      projectionCompression P e := by
    simp only [projectionCompression, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hs, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc P P e, hi]
  apply denseRange_of_adjoint_injective
  apply (e.adjoint.comp P).self_comp_adjoint_injective_iff.mp
  simpa only [← ContinuousLinearMap.coe_comp', hg] using hinj

variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def coordinateEmbedding (j : J) : H →L[ℂ] PiLp 2 (fun _ : J => H) :=
  (PiLp.proj 2 (fun _ : J => H) j).adjoint

theorem coordinateEmbedding_apply (j : J) (x : H) :
    coordinateEmbedding j x = PiLp.single 2 j x := by
  apply ext_inner_right ℂ
  intro y
  simp only [coordinateEmbedding, ContinuousLinearMap.adjoint_inner_left,
    PiLp.inner_apply, PiLp.ofLp_single]
  simp only [Pi.single_apply, PiLp.proj_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem coordinateEmbedding_injective (j : J) :
    Function.Injective (coordinateEmbedding j : H →L[ℂ] PiLp 2 (fun _ : J => H)) := by
  intro x y h
  simpa only [coordinateEmbedding_apply, PiLp.single_eq_same] using
    congrArg (fun v : PiLp 2 (fun _ : J => H) => v j) h

noncomputable def deletedAdjointCoordinates
    (R : PiLp 2 (fun _ : J => H) →L[ℂ] F) (j : J) (ω : F) : {i : J // i ≠ j} → H :=
  fun i => R.adjoint ω i

theorem rowKernelCoordinate_injective
    (R : PiLp 2 (fun _ : J => H) →L[ℂ] F) (B : F →L[ℂ] F) (j : J)
    (hRB : (R.comp R.adjoint).comp B = 1)
    (hdel : Function.Injective (deletedAdjointCoordinates R j)) :
    Function.Injective
      (projectionCompression (rowKernelProjection R B) (coordinateEmbedding j)) := by
  apply rowKernelCompression_injective R B _ hRB (coordinateEmbedding_injective j)
  intro ω x hx
  apply hdel
  funext i
  simp only [deletedAdjointCoordinates, hx, coordinateEmbedding_apply,
    PiLp.single_eq_of_ne 2 i.property, map_zero, PiLp.zero_apply]

theorem rowKernelCoordinate_denseRange
    (R : PiLp 2 (fun _ : J => H) →L[ℂ] F) (B : F →L[ℂ] F) (j : J)
    (hRB : (R.comp R.adjoint).comp B = 1)
    (hdel : Function.Injective (deletedAdjointCoordinates R j)) :
    DenseRange ((PiLp.proj 2 (fun _ : J => H) j).comp (rowKernelProjection R B)) := by
  simpa only [coordinateEmbedding, ContinuousLinearMap.adjoint_adjoint] using
    projectionCoordinate_denseRange (rowKernelProjection R B) (coordinateEmbedding j)
      (rowKernelProjection_adjoint R B hRB) (rowKernelProjection_idempotent R B hRB)
      (rowKernelCoordinate_injective R B j hRB hdel)

theorem exists_invertible_rowKernelCoordinate
    (R : PiLp 2 (fun _ : J => H) →L[ℂ] F) (j : J)
    (hR : IsUnit (R.comp R.adjoint))
    (hdel : Function.Injective (deletedAdjointCoordinates R j)) :
    ∃ B : F →L[ℂ] F, (R.comp R.adjoint).comp B = 1 ∧
      B.comp (R.comp R.adjoint) = 1 ∧
      Function.Injective (projectionCompression (rowKernelProjection R B) (coordinateEmbedding j)) ∧
      DenseRange ((PiLp.proj 2 (fun _ : J => H) j).comp (rowKernelProjection R B)) := by
  obtain ⟨B, hB, hB'⟩ := isUnit_iff_exists.mp hR
  exact ⟨B, hB, hB', rowKernelCoordinate_injective R B j hB hdel,
    rowKernelCoordinate_denseRange R B j hB hdel⟩

end FreeComplements
