import FreeComplements.Operator.RectangularResolvent
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-! # Positive contractive resolvents and the exact projected Gram operator -/

namespace FreeComplements
open Complementation CStarAbsorption
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem rectangularResolvent_nonneg (R : E →L[ℂ] F) : 0 ≤ rectangularResolvent R := by
  simpa only [one_smul, rectangularResolvent] using
    resolvent_inverse_nonneg (R.comp R.adjoint) (rectangularGram_nonneg R) 1 zero_le_one

theorem rectangularResolvent_le_one (R : E →L[ℂ] F) : rectangularResolvent R ≤ 1 := by
  simpa only [Ring.inverse_one, rectangularResolvent] using
    CStarAlgebra.ringInverse_le_ringInverse
      (show (1 : F →L[ℂ] F) ≤ 1 + R.comp R.adjoint from
        le_add_of_nonneg_right (rectangularGram_nonneg R)) isStrictlyPositive_one

theorem rectangularResolvent_norm_le_one (R : E →L[ℂ] F) : ‖rectangularResolvent R‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg _ (rectangularResolvent_nonneg R)).mpr
    (rectangularResolvent_le_one R)

theorem rectangularResolvent_adjoint (R : E →L[ℂ] F) :
    (rectangularResolvent R).adjoint = rectangularResolvent R :=
  (IsSelfAdjoint.of_nonneg (rectangularResolvent_nonneg R)).star_eq

theorem rectangularGram_mul_resolvent (R : E →L[ℂ] F) :
    (R.comp R.adjoint) * rectangularResolvent R = 1 - rectangularResolvent R := by
  have h := rectangularResolvent_inverse R
  rw [add_mul, one_mul] at h
  exact eq_sub_of_add_eq' h

theorem rectangularResolvent_mul_gram (R : E →L[ℂ] F) :
    rectangularResolvent R * (R.comp R.adjoint) = 1 - rectangularResolvent R := by
  have h : rectangularResolvent R * (1 + R.comp R.adjoint) = 1 :=
    Ring.inverse_mul_cancel _ (isUnit_one_add_positive _ (rectangularGram_nonneg R))
  rw [mul_add, mul_one] at h
  exact eq_sub_of_add_eq' h

theorem projectedRow_gram (P : E →L[ℂ] E) (e : F →L[ℂ] E) (T : F →L[ℂ] F)
    (hs : P.adjoint = P) (hi : P.comp P = P) :
    (T.comp (e.adjoint.comp P)).comp (T.comp (e.adjoint.comp P)).adjoint =
      T.comp ((projectionCompression P e).comp T.adjoint) := by
  simp only [projectionCompression, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hs, ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc P P, hi]

theorem foxAmplifyingRow_gram {n : ℕ} {g : FreeGroup (Fin n)}
    (hg : RootFree g) (j : Fin n) (m : ℕ) :
    (foxAmplifyingRow hg j m).comp (foxAmplifyingRow hg j m).adjoint =
      (amplifyingOperator (FreeGroup.of j) g m).comp
        ((projectionCompression (foxKernelProjection hg) (coordinateEmbedding j)).comp
          (amplifyingOperator (FreeGroup.of j) g m).adjoint) := by
  simpa only [foxAmplifyingRow, coordinateEmbedding, ContinuousLinearMap.adjoint_adjoint] using
    projectedRow_gram (foxKernelProjection hg) (coordinateEmbedding j)
      (amplifyingOperator (FreeGroup.of j) g m) (foxKernelProjection_properties hg).1
      (foxKernelProjection_properties hg).2.1

theorem rectangularResolvent_mem (R : E →L[ℂ] F)
    (S : StarSubalgebra ℂ (F →L[ℂ] F)) (hS : IsClosed (S : Set (F →L[ℂ] F)))
    (hR : R.comp R.adjoint ∈ S) : rectangularResolvent R ∈ S := by
  letI hclosed : IsClosed (S : Set (F →L[ℂ] F)) := hS
  have he := resolvent_cfc_eq_inverse (R.comp R.adjoint) (rectangularGram_nonneg R)
    1 zero_le_one
  simp only [one_smul, one_mul] at he
  rw [rectangularResolvent, ← he]
  exact cfc_mem (𝕜' := ℂ) (fun s : ℝ => (1 + s)⁻¹) hR

end FreeComplements
