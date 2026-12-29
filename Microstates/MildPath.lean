import Microstates.DriverCentered
import Microstates.MartingaleSum
import Microstates.MildProduct

namespace Microstates.MildPath
open MildLimit MildDamping DyadicPrefix
open AdaptedLimit DyadicLimit
open DyadicUnitary Filter
open scoped Topology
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

local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))

def actual (t : ℝ) (n : ℕ) := ∑ k ∈ Finset.range (2^n),
  weights t (‖w‖^2/2) n k • (inc (path G w) t n k * (V G w (mesh t n k)).val)

def radius (t : ℝ) (n : ℕ) :=
  Real.sqrt (2*(coeff G w t * (1/2:ℝ)^n)) / (1 - Real.sqrt (1/2))

theorem vanishes (t : ℝ) : Tendsto (radius G w t) atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (coeff G w t)).const_mul 2
  simpa only [mul_zero,Real.sqrt_zero,zero_div] using h.sqrt.div_const (1 - Real.sqrt (1/2))

include ht

theorem bound (n : ℕ) :
    ‖J (MildProduct.sums G w t n - actual G w t n)‖^2 ≤
      t * (2 * ‖w‖ * radius G w t n)^2 := by
  let W := fun k => past G m (mesh t n k)
  let Y := fun k => initial G w t n k - (V G w (mesh t n k)).val
  have mon : Monotone W := (TimePast.mono _ _).comp (strict ht n).monotone
  have hx (k : ℕ) : inc (path G w) t n k ∈ W (k+1) := by
    apply (W (k+1)).smul_mem
    exact sub_mem (driver G w (by unfold mesh; positivity) le_rfl)
      (driver G w (by unfold mesh; positivity) ((strict ht n) (Nat.lt_succ_self k)).le)
  have hy (k : ℕ) : Y k ∈ W k :=
    sub_mem (PrefixTurn.adapted G w ht n k) (AdaptedLimit.adapted G w _)
  have hr (k : ℕ) (hk : k < 2^n) : ‖J (Y k)‖ ≤ radius G w t n := by
    simpa only [Y,map_sub,← dist_eq_norm] using PrefixBound.uniform G w ht n k hk.le
  have h := MartingaleSum.bound (state (H G)) mon (inc (path G w) t n) Y
    (weights t (‖w‖^2/2) n) hx hy (DriverCentered.mesh_centered G w ht n)
    (2^n) (DyadicUnitary.size G w ht n) hr (fun i hi => MildLimit.bounded ht (by positivity) n i hi.le)
  have e : ((2^n : ℕ):ℝ) * (Real.sqrt (t/2^n)*(2*‖w‖)*radius G w t n)^2 =
      t * (2 * ‖w‖ * radius G w t n)^2 := by
    rw [mul_assoc (Real.sqrt _),mul_pow,Real.sq_sqrt (by positivity),← mul_assoc]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
  rw [e] at h
  simp only [MildProduct.sums,MildSum.integral,actual,← Finset.sum_sub_distrib,
    ← smul_sub,← mul_sub]
  exact h

theorem limit : Tendsto (fun n => J (actual G w t n)) atTop
    (𝓝 (J ((V G w t).val - decay (t*(‖w‖^2/2)) • (1:Alg (H G))))) := by
  have hl := (((vanishes G w t).const_mul (2*‖w‖)).pow 2).const_mul t
  rw [mul_zero,show (0:ℝ)^2 = 0 by norm_num,mul_zero] at hl
  have h := (squeeze_zero (fun _ => sq_nonneg _) (bound G w ht) hl).sqrt
  simp only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at h
  have e := (MildProduct.limit G w ht).sub (tendsto_zero_iff_norm_tendsto_zero.mpr h)
  simpa only [map_sub,sub_sub_cancel,sub_zero] using e

end
end Microstates.MildPath
