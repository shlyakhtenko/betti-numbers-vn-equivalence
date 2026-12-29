import FreeComplements.Operator.ClosedCutoffConvergence
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-! # F02: positive-part kernel characterization and scaling -/

namespace FreeComplements
open CStarAbsorption Filter
open scoped Topology
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

omit [PartialOrder B] [StarOrderedRing B] in
theorem shifted_posPart_eq_cfc (X : B) (hX : IsSelfAdjoint X) (t : ℝ) :
    (X - t • (1 : B))⁺ = cfc (fun x : ℝ => max (x - t) 0) X := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  have hc : cfc (fun x : ℝ => x - t) X = X - t • 1 := by
    rw [cfc_sub (fun x : ℝ => x) (fun _ : ℝ => t) X
      continuous_id.continuousOn continuous_const.continuousOn,
      cfc_id' ℝ X hX, cfc_const t X hX, Algebra.algebraMap_eq_smul_one]
  rw [← hc, ← cfc_comp (fun x : ℝ => x⁺) (fun x : ℝ => x - t) X hX]
  rfl

omit [PartialOrder B] [StarOrderedRing B] in
theorem closedCutoffApprox_posPart (X : B) (hX : IsSelfAdjoint X) (t : ℝ) (j : ℕ) :
    closedCutoffApprox (X - t • (1 : B))⁺ 0 j = closedCutoffApprox X t j := by
  rw [shifted_posPart_eq_cfc X hX t]
  unfold closedCutoffApprox
  rw [← cfc_comp (closedCutoffScalar j 0) (fun x : ℝ => max (x - t) 0) X hX
    (closedCutoffScalar_continuous j 0).continuousOn
    ((continuous_id.sub continuous_const).max continuous_const).continuousOn]
  apply cfc_congr
  intro x hx
  simp only [Function.comp_apply, closedCutoffScalar, sub_zero, max_eq_left (le_max_right _ _)]

omit [PartialOrder B] [StarOrderedRing B] in
theorem shifted_posPart_smul (X : B) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (a • X - t • (1 : B))⁺ = a • (X - (t / a) • (1 : B))⁺ := by
  rw [← CFC.posPart_smul_of_nonneg ha.le, smul_sub, smul_smul]
  congr 2
  field_simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem closedCutoffLimit_posPart (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (t : ℝ) :
    closedCutoffLimit (X - t • (1 : H →L[ℂ] H))⁺ 0 = closedCutoffLimit X t := by
  apply ContinuousLinearMap.ext
  intro x
  have ht := (closedCutoffLimit_spec (X - t • (1 : H →L[ℂ] H))⁺ 0).2.2 x
  simp only [closedCutoffApprox_posPart X hX t] at ht
  exact tendsto_nhds_unique ht ((closedCutoffLimit_spec X t).2.2 x)

theorem closedCutoffLimit_eq_posPart_kernelProjection (X : H →L[ℂ] H)
    (hX : IsSelfAdjoint X) (t : ℝ) :
    closedCutoffLimit X t = ((X - t • (1 : H →L[ℂ] H))⁺).ker.starProjection := by
  exact (closedCutoffLimit_posPart X hX t).symm.trans
    (closedCutoffLimit_zero_eq_kernelProjection (X - t • (1 : H →L[ℂ] H))⁺
      (CFC.posPart_nonneg (X - t • (1 : H →L[ℂ] H))))

theorem operator_kernelProjection_eq (X Y : H →L[ℂ] H) (h : X.ker = Y.ker) :
    X.ker.starProjection = Y.ker.starProjection := by
  congr 1

theorem closedCutoffLimit_smul (X : H →L[ℂ] H) (hX : IsSelfAdjoint X)
    {a : ℝ} (ha : 0 < a) (t : ℝ) :
    closedCutoffLimit (a • X) t = closedCutoffLimit X (t / a) := by
  rw [closedCutoffLimit_eq_posPart_kernelProjection _ ((IsSelfAdjoint.all a).smul hX) t,
    closedCutoffLimit_eq_posPart_kernelProjection X hX (t / a)]
  apply operator_kernelProjection_eq
  rw [shifted_posPart_smul X ha t]
  ext x
  change a • ((X - (t / a) • (1 : H →L[ℂ] H))⁺) x = 0 ↔
    ((X - (t / a) • (1 : H →L[ℂ] H))⁺) x = 0
  simp only [smul_eq_zero, ne_of_gt ha, false_or]

end FreeComplements
