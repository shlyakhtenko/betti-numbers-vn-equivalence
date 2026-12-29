import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Microstates.FibreRoute
open ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
abbrev Space (I H : Type*) [NormedAddCommGroup H] := lp (fun _ : I => H) 2
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "W" => Space I H

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem mass (x : W) : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) x

variable (e : Equiv.Perm I) (T : I → (H →L[ℂ] H)) (h : ∀ (i : I) (x : H), ‖T i x‖ ≤ ‖x‖)

omit [CompleteSpace H] in
include h in
theorem bound (x : W) :
    Summable (fun i => ‖T i (x (e i))‖ ^ 2) ∧
      (∑' i, ‖T i (x (e i))‖ ^ 2) ≤ ‖x‖ ^ 2 := by
  have hm : HasSum (fun i => ‖x (e i)‖ ^ 2) (‖x‖ ^ 2) := e.hasSum_iff.mpr (mass x)
  have hl (i) := pow_le_pow_left₀ (norm_nonneg _) (h i (x (e i))) 2
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hl hm.summable
  exact ⟨hs,(hs.tsum_le_tsum hl hm.summable).trans_eq hm.tsum_eq⟩

def route (h : ∀ (i : I) (x : H), ‖T i x‖ ≤ ‖x‖) : W →L[ℂ] W := by
  let L : W →ₗ[ℂ] W := {
    toFun := fun x => ⟨fun i => T i (x (e i)),by
      apply memℓp_gen
      simp only [ENNReal.toReal_ofNat,Real.rpow_two]
      exact (bound e T h x).1⟩
    map_add' := fun x y => lp.ext (funext fun i => map_add (T i) (x (e i)) (y (e i)))
    map_smul' := fun c x => lp.ext (funext fun i => map_smul (T i) c (x (e i))) }
  refine L.mkContinuous 1 (fun x => ?_)
  rw [one_mul]
  have hsq := (mass (L x)).tsum_eq.symm.trans_le (bound e T h x).2
  exact le_of_sq_le_sq hsq (norm_nonneg _)

theorem coord (x : W) (i : I) : route e T h x i = T i (x (e i)) := rfl

theorem adj (U : I → (H →L[ℂ] H)) (k : ∀ (i : I) (x : H), ‖U i x‖ ≤ ‖x‖)
    (he : ∀ i, star (T i) = U (e i)) :
    star (route e T h) = route e.symm U k := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [star_eq_adjoint,adjoint_inner_left,← (lp.hasSum_inner (𝕜 := ℂ) x (route e T h y)).tsum_eq,
    ← (lp.hasSum_inner (𝕜 := ℂ) (route e.symm U k x) y).tsum_eq,
    ← e.tsum_eq (fun i => ⟪route e.symm U k x i,y i⟫_ℂ)]
  apply tsum_congr
  intro i
  rw [coord,coord,e.symm_apply_apply,← he,star_eq_adjoint,adjoint_inner_left]

end
end Microstates.FibreRoute
