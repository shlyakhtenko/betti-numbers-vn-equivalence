import FreeComplements.Operator.PolarVonNeumann
import Mathlib.Analysis.CStarAlgebra.Projection

/-! # P06: the finite-trace inequality for disjoint projection ranges -/

namespace FreeComplements
open CStarAbsorption
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
theorem disjoint_orthogonalProjection_injOn (U W : Submodule ℂ H)
    [CompleteSpace U] [CompleteSpace W] (h : Disjoint U W) :
    Set.InjOn Wᗮ.starProjection U := by
  intro x hx y hy he
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp h (x - y) (U.sub_mem hx hy)
  rw [← W.orthogonal_orthogonal, ← Wᗮ.ker_starProjection]
  change Wᗮ.starProjection (x - y) = 0
  simpa only [map_sub, sub_eq_zero] using he
theorem polarOperator_final_le (T : H →L[ℂ] H) (W : Submodule ℂ H)
    [CompleteSpace W] (hT : T.range ≤ W) :
    (polarOperator T) * (polarOperator T).adjoint ≤ W.starProjection := by
  change (polarOperator T).comp (polarOperator T).adjoint ≤ W.starProjection
  rw [polarOperator_final]
  apply (isStarProjection_starProjection.le_iff_mul_eq_right
    isStarProjection_starProjection).mpr
  ext x
  exact W.starProjection_eq_self_iff.mpr
    (T.range.topologicalClosure_minimal hT
      (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
      (T.range.topologicalClosure.starProjection_apply_mem x))
theorem disjoint_subspaces_polar_support (V : VonNeumannAlgebra H)
    (U W : Submodule ℂ H) [CompleteSpace U] [CompleteSpace W]
    (hU : U.starProjection ∈ V) (hW : W.starProjection ∈ V) (h : Disjoint U W) :
    ∃ v : H →L[ℂ] H, v ∈ V ∧ v.adjoint * v = U.starProjection ∧
      v * v.adjoint ≤ 1 - W.starProjection := by
  let T := Wᗮ.starProjection.comp U.starProjection
  have hT : T ∈ V := by
    change Wᗮ.starProjection * U.starProjection ∈ V
    rw [W.starProjection_orthogonal']
    exact mul_mem (sub_mem (one_mem V) hW) hU
  refine ⟨polarOperator T, polarOperator_mem V T hT, ?_, ?_⟩
  · exact polarOperator_initial_restriction U Wᗮ.starProjection
      (disjoint_orthogonalProjection_injOn U W h)
  · rw [← W.starProjection_orthogonal']
    apply polarOperator_final_le T Wᗮ
    rintro x ⟨y, rfl⟩
    exact Wᗮ.starProjection_apply_mem _
theorem disjoint_projection_polar_support (V : VonNeumannAlgebra H)
    (p q : H →L[ℂ] H) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpV : p ∈ V) (hqV : q ∈ V) (h : Disjoint p.range q.range) :
    ∃ v : H →L[ℂ] H, v ∈ V ∧ v.adjoint * v = p ∧ v * v.adjoint ≤ 1 - q := by
  letI : CompleteSpace p.range :=
    (ContinuousLinearMap.IsIdempotentElem.isClosed_range hp.isIdempotentElem).completeSpace_coe
  letI : CompleteSpace q.range :=
    (ContinuousLinearMap.IsIdempotentElem.isClosed_range hq.isIdempotentElem).completeSpace_coe
  have hep := (isStarProjection_iff_eq_starProjection_range.mp hp).choose_spec
  have heq := (isStarProjection_iff_eq_starProjection_range.mp hq).choose_spec
  have hpV' : p.range.starProjection ∈ V := hep ▸ hpV
  have hqV' : q.range.starProjection ∈ V := heq ▸ hqV
  simpa only [← hep, ← heq] using
    disjoint_subspaces_polar_support V p.range q.range hpV' hqV' h
theorem finiteTrace_disjoint_projection_le (V : VonNeumannAlgebra H)
    (τ : V.toStarSubalgebra →ₗ[ℂ] ℂ) (hpos : ∀ a, 0 ≤ a → 0 ≤ τ a)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (p q : V.toStarSubalgebra) (hp : IsStarProjection p.val)
    (hq : IsStarProjection q.val) (h : Disjoint p.val.range q.val.range) :
    τ p + τ q ≤ τ 1 := by
  letI : StarOrderedRing V.toStarSubalgebra := vonNeumannStarOrderedRing V
  obtain ⟨v, hv, hi, hf⟩ := disjoint_projection_polar_support V p.val q.val
    hp hq p.property q.property h
  let w : V.toStarSubalgebra := ⟨v, hv⟩
  have hi' : star w * w = p := Subtype.ext hi
  have hf' : w * star w ≤ 1 - q := hf
  have hm : τ (w * star w) ≤ τ (1 - q) := by
    apply sub_nonneg.mp
    simpa only [map_sub] using hpos ((1 - q) - w * star w) (sub_nonneg.mpr hf')
  calc
    τ p + τ q = τ (w * star w) + τ q := by rw [← hi', hτ]
    _ ≤ τ (1 - q) + τ q := add_le_add hm le_rfl
    _ = τ 1 := by rw [map_sub, sub_add_cancel]

theorem normalizedTrace_disjoint_projection_le_one (V : VonNeumannAlgebra H)
    (τ : V.toStarSubalgebra →ₗ[ℂ] ℂ) (hpos : ∀ a, 0 ≤ a → 0 ≤ τ a)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (h1 : τ 1 = 1)
    (p q : V.toStarSubalgebra) (hp : IsStarProjection p.val)
    (hq : IsStarProjection q.val) (h : Disjoint p.val.range q.val.range) :
    τ p + τ q ≤ 1 := by
  simpa only [h1] using finiteTrace_disjoint_projection_le V τ hpos hτ p q hp hq h

end FreeComplements
