import Microstates.VectorOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

namespace Microstates.FunctionalCutoff
open ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def value (v : E) : (E →L[ℂ] E) →L[ℝ] ℝ := Complex.reCLM.comp (VectorOrder.form v)

omit [CompleteSpace E] in
theorem value_apply (v : E) (T : E →L[ℂ] E) : value v T = (⟪v,T v⟫_ℂ).re := rfl

omit [CompleteSpace E] in
theorem mono (v : E) {T U : E →L[ℂ] E} (h : T ≤ U) : value v T ≤ value v U := by
  rw [ContinuousLinearMap.le_def,isPositive_iff_complex] at h
  apply sub_nonneg.mp
  rw [← map_sub,value_apply,← inner_conj_symm (𝕜 := ℂ),Complex.conj_re]
  exact (h v).2

def gram (T : E →L[ℂ] F) := (adjoint T).comp T

theorem positive (T : E →L[ℂ] F) : 0 ≤ gram T := by
  rw [ContinuousLinearMap.le_def,sub_zero,isPositive_iff]
  exact ⟨by intro x y; simp [gram,adjoint_inner_left,adjoint_inner_right],
    fun x => by
      rw [gram,comp_apply,adjoint_inner_left,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
      exact Complex.nonneg_iff.mpr ⟨sq_nonneg ‖T x‖,rfl⟩⟩

theorem square (T : E →L[ℂ] F) (x : E) : value x (gram T) = ‖T x‖^2 := by
  rw [value_apply,gram,comp_apply,adjoint_inner_right]
  rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
  rfl

def ramp (a x : ℝ) := min 1 (max x 0 / a^2)

theorem continuous (a : ℝ) : Continuous (ramp a) := by
  unfold ramp
  fun_prop

theorem unit (a x : ℝ) : ramp a x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) (sq_nonneg _)),min_le_left _ _⟩

theorem scalar {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : a^2 * ramp a x ^ 2 ≤ x := by
  have h : ramp a x ≤ x / a^2 := by rw [ramp,max_eq_left hx]; exact min_le_right _ _
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp ((pow_le_of_le_one (unit a x).1 (unit a x).2
    (by decide : (2:ℕ) ≠ 0)).trans h)

def cut (T : E →L[ℂ] F) (a : ℝ) := cfc (ramp a) (gram T)

theorem contraction (T : E →L[ℂ] F) (a : ℝ) (v : E) : ‖cut T a v‖ ≤ ‖v‖ := by
  have h : ‖cut T a‖ ≤ 1 := norm_cfc_le zero_le_one fun x _ => by
    rw [Real.norm_of_nonneg (unit a x).1]
    exact (unit a x).2
  exact ((cut T a).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h)

theorem mass (T : E →L[ℂ] F) (a : ℝ) (v : E) :
    value v (cfc (fun t => ramp a t ^ 2) (gram T)) = ‖cut T a v‖^2 := by
  have hs := (positive T).isSelfAdjoint
  rw [cfc_pow _ _ _ (continuous a).continuousOn hs,pow_two,← square (cut T a)]
  have e : star (cut T a) = cut T a := IsSelfAdjoint.cfc
  change _ = value v ((adjoint (cut T a)).comp (cut T a))
  rw [← star_eq_adjoint,e]
  rfl

theorem bound (T : E →L[ℂ] F) {a : ℝ} (ha : 0 < a) (v : E) :
    a * ‖cut T a v‖ ≤ ‖T v‖ := by
  have hs := (positive T).isSelfAdjoint
  have hc := ((continuous a).pow 2).continuousOn (s := spectrum ℝ (gram T))
  have h := (cfc_le_iff (fun x => a^2 * ramp a x ^ 2) id (gram T)
    (continuousOn_const.mul hc) continuousOn_id hs).mpr
      (fun _ hx => scalar ha (spectrum_nonneg_of_nonneg (positive T) hx))
  rw [cfc_id ℝ _ hs,cfc_const_mul _ _ _ hc] at h
  have he := mono v h
  rw [map_smul,smul_eq_mul,mass,square,← mul_pow] at he
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp he

end
end Microstates.FunctionalCutoff
