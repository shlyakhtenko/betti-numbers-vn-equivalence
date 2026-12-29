import Microstates.Fubini
import Microstates.RightCommutant

/-! Amplification on an arbitrary Hilbert direct sum. Passing to blocks
shows that the image of L(G) is in the bicommutant of the group shifts. -/
namespace Microstates.Amplification

open Fubini Complementation ContinuousLinearMap
noncomputable section

variable {I G : Type*}
local notation "H" => GroupHilbert G
local notation "B" => (H →L[ℂ] H)
local notation "W" => Fibres I G
local notation "C" => (W →L[ℂ] W)

theorem bound (T : B) (v : W) :
    Summable (fun i => ‖T (v i)‖ ^ 2) ∧
      (∑' i, ‖T (v i)‖ ^ 2) ≤ (‖T‖ * ‖v‖) ^ 2 := by
  have hu := (mass v).mul_left (‖T‖ ^ 2)
  have hb (i : I) : ‖T (v i)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖v i‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) _
  have hs := Summable.of_nonneg_of_le (fun i => sq_nonneg _) hb hu.summable
  rw [mul_pow]
  exact ⟨hs, (hs.tsum_le_tsum hb hu.summable).trans_eq hu.tsum_eq⟩

variable (I)

def applyLinear (T : B) : W →ₗ[ℂ] W where
  toFun v := ⟨fun i => T (v i), by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (bound T v).1⟩
  map_add' x y := lp.ext (funext fun i => map_add T (x i) (y i))
  map_smul' z x := lp.ext (funext fun i => map_smul T z (x i))

def operator (T : B) : C :=
  (applyLinear I T).mkContinuous ‖T‖ fun v => by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← (mass _).tsum_eq]
    exact (bound T v).2

theorem apply_op (T : B) (v : W) (i : I) : operator I T v i = T (v i) := rfl

theorem adj (T : B) : operator I (star T) = star (operator I T) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [star_eq_adjoint (operator I T), adjoint_inner_left]
  rw [← (lp.hasSum_inner (𝕜 := ℂ) (operator I (star T) v) w).tsum_eq,
    ← (lp.hasSum_inner (𝕜 := ℂ) v (operator I T w)).tsum_eq]
  apply tsum_congr
  intro i
  simp only [apply_op, star_eq_adjoint, adjoint_inner_left]

def amplify : B →⋆ₐ[ℂ] C where
  toFun := operator I
  map_zero' := by ext v; rfl
  map_one' := by ext v; rfl
  map_add' _ _ := by ext v; rfl
  map_mul' _ _ := by ext v; rfl
  commutes' z := by ext v; rfl
  map_star' := adj I

variable {I}
theorem coord (T : B) (v : W) (i : I) : amplify I T v i = T (v i) := rfl

theorem single [DecidableEq I] (T : B) (j : I) (x : H) :
    amplify I T (lp.single 2 j x) = lp.single 2 j (T x) := by
  apply lp.ext
  funext k
  rw [coord]
  by_cases h : k = j
  · subst k
    simp
  · simp [Pi.single_eq_of_ne h]

theorem injective [Nonempty I] : Function.Injective (amplify (G := G) I) := by
  classical
  obtain ⟨j⟩ := ‹Nonempty I›
  intro T S h
  apply ContinuousLinearMap.ext
  intro x
  have he := congrArg (fun L : C => L (lp.single 2 j x) j) h
  simpa only [coord, lp.single_apply_self] using he

variable [Group G]
/-- Commutation with the shifts implies commutation with every amplified group operator. -/
theorem commute {T : B} (hT : T ∈ groupVonNeumannAlgebra G) {L : C}
    (hL : ∀ g : G, amplify I (leftRegularOperator g) * L = L * amplify I (leftRegularOperator g)) :
    amplify I T * L = L * amplify I T := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num)
  intro j
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  let b : B := (lp.evalCLM ℂ (fun _ : I => H) 2 i).comp
    (L.comp (lp.singleContinuousLinearMap ℂ (fun _ : I => H) 2 j))
  have hcomm (g : G) : leftRegularOperator g * b = b * leftRegularOperator g := by
    apply ContinuousLinearMap.ext
    intro y
    have he := DFunLike.congr_fun (hL g) (lp.single 2 j y)
    rw [mul_apply, mul_apply, single] at he
    exact congrArg (fun z : W => z i) he
  have he := DFunLike.congr_fun
    (RightCommutant.commute (groupVonNeumann_commutes_right hT) hcomm) x
  simp only [comp_apply, mul_apply, lp.singleContinuousLinearMap_apply, single]
  exact he

end
end Microstates.Amplification
