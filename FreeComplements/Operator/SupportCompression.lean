import FreeComplements.Operator.SupportInequality

/-! # P07: actual retained projection and its finite-trace lower bound -/

namespace FreeComplements
open CStarAbsorption
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem polarOperator_mul_of_mul_eq (T e : H →L[ℂ] H) (h : T * e = T) :
    polarOperator T * e = polarOperator T := by
  ext x
  change polarOperator T (e x) = polarOperator T x
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply polarOperator_zero_on_ker
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg (fun A : H →L[ℂ] H => A x) h)

theorem polarOperator_initial_isStarProjection (T : H →L[ℂ] H) :
    IsStarProjection ((polarOperator T).adjoint * polarOperator T) := by
  change IsStarProjection ((polarOperator T).adjoint.comp (polarOperator T))
  rw [polarOperator_initial_ker]
  exact isStarProjection_starProjection

theorem polarOperator_initial_le (T e : H →L[ℂ] H) (he : IsStarProjection e)
    (h : T * e = T) : (polarOperator T).adjoint * polarOperator T ≤ e := by
  apply ((polarOperator_initial_isStarProjection T).le_iff_mul_eq_left he).mpr
  rw [mul_assoc, polarOperator_mul_of_mul_eq T e h]

theorem polarOperator_final_le_projection (T f : H →L[ℂ] H) (hf : IsStarProjection f)
    (h : f * T = T) : polarOperator T * (polarOperator T).adjoint ≤ f := by
  letI : CompleteSpace f.range :=
    (ContinuousLinearMap.IsIdempotentElem.isClosed_range hf.isIdempotentElem).completeSpace_coe
  have heq := (isStarProjection_iff_eq_starProjection_range.mp hf).choose_spec
  rw [heq]
  apply polarOperator_final_le T f.range
  rintro x ⟨y, rfl⟩
  exact ⟨T y, congrArg (fun A : H →L[ℂ] H => A y) h⟩

theorem operator_mul_polar_initial_complement (T : H →L[ℂ] H) :
    T * (1 - (polarOperator T).adjoint * polarOperator T) = 0 := by
  have hi : (polarOperator T).adjoint * polarOperator T = T.kerᗮ.starProjection :=
    polarOperator_initial_ker T
  rw [hi, T.ker.starProjection_orthogonal', sub_sub_cancel]
  ext x
  exact T.ker.starProjection_apply_mem x

theorem operator_mul_polar_initial (T : H →L[ℂ] H) :
    T * ((polarOperator T).adjoint * polarOperator T) = T := by
  have h := operator_mul_polar_initial_complement T
  rw [mul_sub, mul_one] at h
  exact (sub_eq_zero.mp h).symm

theorem exists_trace_retained_projection (V : VonNeumannAlgebra H)
    (τ : V.toStarSubalgebra →ₗ[ℂ] ℂ) (hpos : ∀ a, 0 ≤ a → 0 ≤ τ a)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (D e f : V.toStarSubalgebra) (he : IsStarProjection e.val)
    (hf : IsStarProjection f.val) :
    ∃ p : V.toStarSubalgebra, IsStarProjection p.val ∧ p ≤ e ∧
      f * D * p = 0 ∧ τ e - τ f ≤ τ p := by
  letI : StarOrderedRing V.toStarSubalgebra := vonNeumannStarOrderedRing V
  let T : H →L[ℂ] H := f.val * D.val * e.val
  have hT : T ∈ V := mul_mem (mul_mem f.property D.property) e.property
  have hTe : T * e.val = T := by
    dsimp [T]
    rw [mul_assoc, he.isIdempotentElem]
  have hfT : f.val * T = T := by
    dsimp [T]
    rw [← mul_assoc, ← mul_assoc, hf.isIdempotentElem]
  let v : V.toStarSubalgebra := ⟨polarOperator T, polarOperator_mem V T hT⟩
  let r : V.toStarSubalgebra := star v * v
  have hr : IsStarProjection r.val := polarOperator_initial_isStarProjection T
  have hre : r ≤ e := polarOperator_initial_le T e.val he hTe
  have hp : IsStarProjection (e - r).val := (hr.le_iff_sub he).mp hre
  have hpe : e - r ≤ e := sub_le_self e (show 0 ≤ r from hr.nonneg)
  refine ⟨e - r, hp, hpe, ?_, ?_⟩
  · apply Subtype.ext
    change f.val * D.val * (e - r).val = 0
    have hep : e.val * (e - r).val = (e - r).val :=
      (hp.le_iff_mul_eq_right he).mp hpe
    have hTp : T * (e - r).val = 0 := by
      change T * (e.val - (polarOperator T).adjoint * polarOperator T) = 0
      rw [mul_sub, hTe, operator_mul_polar_initial, sub_self]
    calc
      f.val * D.val * (e - r).val = f.val * D.val * (e.val * (e - r).val) := by
        rw [hep]
      _ = T * (e - r).val := (mul_assoc _ _ _).symm
      _ = 0 := hTp
  · have hff : v * star v ≤ f := polarOperator_final_le_projection T f.val hf hfT
    have hm : τ (v * star v) ≤ τ f := by
      apply sub_nonneg.mp
      simpa only [map_sub] using hpos (f - v * star v) (sub_nonneg.mpr hff)
    have hmr : τ r ≤ τ f := by simpa only [r, hτ] using hm
    rw [map_sub]
    exact sub_le_sub le_rfl hmr
end FreeComplements
