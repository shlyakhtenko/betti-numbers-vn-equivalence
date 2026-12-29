import Microstates.DyadicUnitary

namespace Microstates.DriverVariance
open DrivingField
open DyadicMesh NormedSpace DriverPath ProductGrid
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable (G : Type) [Group G] {m : ℕ}

variable (w : Space (G × Fin m)) {t : ℝ} (ht : 0 < t)


theorem moments {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    (state (H G)).positiveMap (driver G ha hb w) = 0 ∧
    (state (H G)).positiveMap (driver G ha hb w * driver G ha hb w) = (‖w‖:ℂ)^2 := by
  by_cases h : w = 0
  · simp [h]
  let v := ‖w‖⁻¹ • w
  have hn : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖w‖⁻¹),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hw : driver G ha hb w = (‖w‖:ℂ) • driver G ha hb v := by
    rw [Complex.coe_smul,← map_smul]
    exact congrArg _ (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) w).symm
  have hl := DrivingField.law G ha hb v hn
  have hc : (state (H G)).positiveMap (driver G ha hb v) = 0 := WickChain.centered hl
  have hv : (state (H G)).positiveMap (driver G ha hb v * driver G ha hb v) = 1 :=
    WickChain.variance hl (state (H G)).normalized
  rw [hw,smul_mul_assoc,mul_smul_comm,map_smul,hc,smul_zero,map_smul,map_smul,hv]
  simp [sq]

include ht in
theorem increment (n i : ℕ) :
    (state (H G)).positiveMap (inc (path G w) t n i) = 0 ∧
    (state (H G)).positiveMap (inc (path G w) t n i * inc (path G w) t n i) =
      -((t/2^n:ℝ):ℂ) * (‖w‖:ℂ)^2 := by
  have ha : 0 ≤ mesh t n i := by unfold mesh; positivity
  have hb := strict ht n (Nat.lt_succ_self i)
  obtain ⟨hc,hv⟩ := moments G w ha hb
  rw [inc,diff G w ha hb,DriverPath.step,DyadicMesh.length,← Complex.coe_smul,smul_smul,
    smul_mul_assoc,mul_smul_comm,map_smul,map_smul,map_smul,hc,hv]
  simp only [mul_zero,smul_eq_mul,true_and,← mul_assoc,← sq,mul_pow,Complex.I_sq,
    ← Complex.ofReal_pow,Real.sq_sqrt (by positivity : 0 ≤ t/2^n),neg_one_mul]

end
end Microstates.DriverVariance
