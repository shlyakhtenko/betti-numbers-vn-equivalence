import Microstates.DrivingField

namespace Microstates.DriverPath
open DrivingField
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

variable {a b : ℝ}

variable (w : Space (G × Fin m))

def step (ha : 0 ≤ a) (hb : a < b) := Real.sqrt (b-a) • driver G ha hb w

def path (t : ℝ) : Alg (H G) :=
  if h : 0 < t then step G w le_rfl h else 0

def coord (t : ℝ) (p : G × Fin m) :=
  BrownianOrbit.act G p.1 (BrownianNoise.motion G p.2 t)

theorem series (ha : 0 ≤ a) (hb : a < b) :
    HasSum (fun p => w p • (coord G b p - coord G a p)) (step G w ha hb) := by
  have h := (DrivingField.sum G ha hb w).const_smul (Real.sqrt (b-a))
  have eq (p : G × Fin m) : w p • (coord G b p - coord G a p) =
      Real.sqrt (b-a) • (w p • X G m a b p) := by
    rw [coord,coord,← map_sub,BrownianNoise.scaled G p.2 ha hb,smul_comm (Real.sqrt _)]
    rw [BrownianOrbit.formula,mul_smul_comm,smul_mul_assoc]
    unfold X BrownianOrbit.orbit
    rw [BrownianOrbit.formula]
  simp_rw [eq]
  exact h

theorem zero : path G w 0 = 0 := dif_neg (lt_irrefl _)

theorem total (t : ℝ) (ht : 0 ≤ t) :
    HasSum (fun p => w p • coord G t p) (path G w t) := by
  rcases ht.eq_or_lt with rfl|h
  · simp [zero,coord,BrownianNoise.zero]
  rw [path,dif_pos h]
  simpa only [coord,BrownianNoise.zero,map_zero,sub_zero] using series G w le_rfl h

theorem diff (ha : 0 ≤ a) (hb : a < b) :
    path G w b - path G w a = step G w ha hb := by
  apply HasSum.unique _ (series G w ha hb)
  simp only [smul_sub]
  exact (total G w b (ha.trans hb.le)).sub (total G w a ha)

theorem holder (ha : 0 ≤ a) (hb : a < b) :
    ‖path G w b - path G w a‖ ≤ Real.sqrt (b-a) * (2 * ‖w‖) := by
  rw [diff G w ha hb,step,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (DrivingField.bound G ha hb w) (Real.sqrt_nonneg _)

theorem kernel (t : ℝ) : path G w t ∈ NoiseKernel.K G := by
  unfold path
  split
  · unfold step
    rw [← Complex.coe_smul]
    exact (NoiseKernel.K G).smul_mem (DrivingField.kernel G _ _ w) _
  exact (NoiseKernel.K G).zero_mem

end
end Microstates.DriverPath
