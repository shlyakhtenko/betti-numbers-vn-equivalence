import Microstates.MildBound
import Microstates.DyadicMesh

namespace Microstates.MildLimit
open CStarAbsorption BlockProduct MildDamping MildOrthogonal MildBound DyadicMesh Filter
open scoped ComplexOrder Topology
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)

def result (t r M d : ℝ) :=
  Real.sqrt (t * d * (‖embedding τ‖ * ((1 + ‖tr τ‖) * M^2 + r * Real.sqrt d * M))^2) +
    ‖embedding τ‖ * (t * (‖tr τ‖ * Real.sqrt d * M^3 + d * r^2))

theorem scale (n : ℕ) (r M : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    error τ n (d*r) (Real.sqrt d * M) = result τ (n*d) r M d := by
  unfold error result
  rw [mul_pow (Real.sqrt d) M 2,Real.sq_sqrt hd,show (Real.sqrt d * M)^3 = d * Real.sqrt d * M^3 by
    rw [mul_pow,pow_succ,Real.sq_sqrt hd]]
  congr 1
  · congr 1
    ring
  · ring

theorem vanish {t : ℝ} (ht : 0 ≤ t) (r M : ℝ) :
    Tendsto (fun n : ℕ => error τ (2^n) (t/2^n*r) (Real.sqrt (t/2^n)*M)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => t / (2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hc : Continuous (result τ t r M) := by unfold result; fun_prop
  have hh := (hc.tendsto 0).comp h
  rw [show result τ t r M 0 = 0 by simp [result]] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [scale τ _ _ _ (by positivity : 0 ≤ t/2^n)]
  push_cast
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]

def weights (t r : ℝ) (n i : ℕ) := decay ((t - mesh t n i)*r)

theorem recurrence (t r : ℝ) (n i : ℕ) :
    weights t r n i = weights t r n (i+1) * decay (t/2^n*r) := by
  unfold weights
  rw [← MildDamping.add,← DyadicMesh.length t n i]
  congr 1
  ring

theorem last (t : ℝ) (n : ℕ) : mesh t n (2^n) = t := by
  unfold mesh
  push_cast
  exact mul_div_cancel₀ _ (by positivity)

theorem bounded {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (n i : ℕ) (hi : i ≤ 2^n) :
    ‖weights t r n i‖ ≤ 1 :=
  contraction (mul_nonneg (sub_nonneg.mpr (((strict ht n).monotone hi).trans_eq (last t n))) hr)

end
end Microstates.MildLimit
