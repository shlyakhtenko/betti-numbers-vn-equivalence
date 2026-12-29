import FreeComplements.Operator.ClosedCutoffScalar
import CStarAbsorption.VonNeumannStarOrder
import CStarAbsorption.StrongOperatorProducts
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! # F02: continuous cutoff approximants and their strong projection limit -/

namespace FreeComplements
open CStarAbsorption Filter
open scoped Topology
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

noncomputable def closedCutoffApprox (X : B) (t : ℝ) (j : ℕ) : B :=
  cfc (closedCutoffScalar j t) X

theorem closedCutoffApprox_nonneg (X : B) (t : ℝ) (j : ℕ) :
    0 ≤ closedCutoffApprox X t j :=
  cfc_nonneg (fun x _ => closedCutoffScalar_nonneg j t x)

theorem closedCutoffApprox_le_one (X : B) (t : ℝ) (j : ℕ) :
    closedCutoffApprox X t j ≤ 1 :=
  cfc_le_one _ X (fun x _ => closedCutoffScalar_le_one j t x)

theorem closedCutoffApprox_norm_le_one (X : B) (t : ℝ) (j : ℕ) :
    ‖closedCutoffApprox X t j‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg _ (closedCutoffApprox_nonneg X t j)).mpr
    (closedCutoffApprox_le_one X t j)

theorem closedCutoffApprox_antitone (X : B) (t : ℝ) : Antitone (closedCutoffApprox X t) := by
  intro i j hij
  exact cfc_mono (fun x _ => closedCutoffScalar_antitone t x hij)
    (closedCutoffScalar_continuous j t).continuousOn
    (closedCutoffScalar_continuous i t).continuousOn

theorem closedCutoffApprox_threshold_mono (X : B) (j : ℕ) :
    Monotone (fun t => closedCutoffApprox X t j) := by
  intro s t hst
  exact cfc_mono (fun x _ => closedCutoffScalar_threshold_mono j x hst)
    (closedCutoffScalar_continuous j s).continuousOn
    (closedCutoffScalar_continuous j t).continuousOn

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem closedCutoffApprox_exists_limit (X : H →L[ℂ] H) (t : ℝ) :
    ∃ S : H →L[ℂ] H, 0 ≤ S ∧ S ≤ 1 ∧
      ∀ x, Tendsto (fun j => closedCutoffApprox X t j x) atTop (𝓝 (S x)) := by
  simpa only [one_smul] using positive_antitone_sequence_limit (closedCutoffApprox X t) 1
    (closedCutoffApprox_nonneg X t) (closedCutoffApprox_antitone X t)
    (fun j => by simpa only [one_smul] using closedCutoffApprox_le_one X t j)

noncomputable def closedCutoffLimit (X : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  Classical.choose (closedCutoffApprox_exists_limit X t)

theorem closedCutoffLimit_spec (X : H →L[ℂ] H) (t : ℝ) :
    0 ≤ closedCutoffLimit X t ∧ closedCutoffLimit X t ≤ 1 ∧
      ∀ x, Tendsto (fun j => closedCutoffApprox X t j x) atTop
        (𝓝 (closedCutoffLimit X t x)) :=
  Classical.choose_spec (closedCutoffApprox_exists_limit X t)

theorem closedCutoffLimit_mem (V : VonNeumannAlgebra H) (X : H →L[ℂ] H)
    (hX : X ∈ V) (t : ℝ) : closedCutoffLimit X t ∈ V := by
  letI hclosed : IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) :=
    vonNeumann_norm_isClosed V
  apply vonNeumann_strong_limit_mem V (closedCutoffApprox X t) _ atTop
    (fun j => ?_) (closedCutoffLimit_spec X t).2.2
  exact cfc_mem (𝕜' := ℂ) (s := V.toStarSubalgebra) (closedCutoffScalar j t) hX

theorem closedCutoffLimit_norm_le_one (X : H →L[ℂ] H) (t : ℝ) :
    ‖closedCutoffLimit X t‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg _ (closedCutoffLimit_spec X t).1).mpr
    (closedCutoffLimit_spec X t).2.1

theorem closedCutoffApprox_defect (X : B) (hX : 0 ≤ X) (t : ℝ) (j : ℕ) :
    0 ≤ closedCutoffApprox X t j - closedCutoffApprox X t j ^ 2 ∧
      closedCutoffApprox X t j - closedCutoffApprox X t j ^ 2 ≤
        closedCutoffApprox X t j - closedCutoffApprox X t (2 * j) := by
  have hf := closedCutoffScalar_continuous j t
  have hg := closedCutoffScalar_continuous (2 * j) t
  have hs : IsSelfAdjoint X := .of_nonneg hX
  have he : cfc (fun x => closedCutoffScalar j t x - closedCutoffScalar j t x ^ 2) X =
      closedCutoffApprox X t j - closedCutoffApprox X t j ^ 2 := by
    rw [cfc_sub _ _ _ hf.continuousOn (hf.pow 2).continuousOn,
      cfc_pow _ _ _ hf.continuousOn hs]
    rfl
  constructor
  · rw [← he]
    exact cfc_nonneg (fun x _ => (closedCutoffScalar_defect j t x).1)
  · have h := cfc_mono (a := X) (fun x _ => (closedCutoffScalar_defect j t x).2)
      (hf.sub (hf.pow 2)).continuousOn (hf.sub hg).continuousOn
    rw [he, cfc_sub _ _ _ hf.continuousOn hg.continuousOn] at h
    exact h

theorem closedCutoffLimit_sq (X : H →L[ℂ] H) (hX : 0 ≤ X) (t : ℝ) :
    closedCutoffLimit X t ^ 2 = closedCutoffLimit X t := by
  let E := closedCutoffLimit X t
  let T := closedCutoffApprox X t
  have ht := (closedCutoffLimit_spec X t).2.2
  have hsq : ∀ x, Tendsto (fun j => (T j ^ 2) x) atTop (𝓝 ((E ^ 2) x)) := by
    intro x
    simpa only [pow_two] using strongOperator_mul_tendsto atTop T T E E 1
      (closedCutoffApprox_norm_le_one X t) ht ht x
  have hd : ∀ x, Tendsto (fun j => (T j - T j ^ 2) x) atTop (𝓝 ((E - E ^ 2) x)) := by
    intro x
    simpa only [ContinuousLinearMap.sub_apply] using (ht x).sub (hsq x)
  have hp : 0 ≤ E - E ^ 2 := strong_limit_nonneg _ _ atTop
    (Eventually.of_forall fun j => (closedCutoffApprox_defect X hX t j).1) hd
  have hi : Tendsto (fun j : ℕ => 2 * j) atTop atTop :=
    tendsto_atTop_mono (fun j => by change j ≤ 2 * j; omega) tendsto_id
  have hn : 0 ≤ -(E - E ^ 2) := by
    apply strong_limit_nonneg (fun j => (T j - T (2 * j)) - (T j - T j ^ 2)) _ atTop
      (Eventually.of_forall fun j => sub_nonneg.mpr (closedCutoffApprox_defect X hX t j).2)
    intro x
    simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
      sub_self, zero_sub] using ((ht x).sub ((ht x).comp hi)).sub (hd x)
  exact (sub_eq_zero.mp (le_antisymm (neg_nonneg.mp hn) hp)).symm

theorem closedCutoffLimit_adjoint (X : H →L[ℂ] H) (t : ℝ) :
    (closedCutoffLimit X t).adjoint = closedCutoffLimit X t :=
  (IsSelfAdjoint.of_nonneg (closedCutoffLimit_spec X t).1).star_eq

theorem closedCutoffLimit_threshold_mono (X : H →L[ℂ] H) : Monotone (closedCutoffLimit X) := by
  intro s t hst
  apply sub_nonneg.mp
  apply strong_limit_nonneg (fun j => closedCutoffApprox X t j - closedCutoffApprox X s j)
    _ atTop (Eventually.of_forall fun j =>
      sub_nonneg.mpr (closedCutoffApprox_threshold_mono X j hst))
  intro x
  simpa only [ContinuousLinearMap.sub_apply] using
    ((closedCutoffLimit_spec X t).2.2 x).sub ((closedCutoffLimit_spec X s).2.2 x)

theorem closedCutoffLimit_commute (X : H →L[ℂ] H) (t : ℝ) :
    Commute (closedCutoffLimit X t) X := by
  change closedCutoffLimit X t * X = X * closedCutoffLimit X t
  apply ContinuousLinearMap.ext
  intro x
  have he (j : ℕ) : closedCutoffApprox X t j (X x) = X (closedCutoffApprox X t j x) :=
    congrArg (fun T : H →L[ℂ] H => T x) ((Commute.refl X).cfc_real (closedCutoffScalar j t))
  have h1 := (closedCutoffLimit_spec X t).2.2 (X x)
  have h2 := X.continuous.continuousAt.tendsto.comp ((closedCutoffLimit_spec X t).2.2 x)
  simp_rw [he] at h1
  exact tendsto_nhds_unique h1 h2

end FreeComplements
