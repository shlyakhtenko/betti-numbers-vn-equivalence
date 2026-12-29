import Microstates.UnitaryLimit

namespace Microstates.DyadicTrace
open CStarAbsorption Filter
open scoped ComplexOrder Topology InnerProductSpace
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem gap {u v : A} (hu : u ∈ unitary A) (hv : v ∈ unitary A) :
    dist (J v) (J u) ^ 2 ≤ 2 * ‖τ.positiveMap (u * star v) - 1‖ := by
  have h := (abs_le.mp (Complex.abs_re_le_norm (τ.positiveMap (u * star v) - 1))).1
  have e : τ.positiveMap (star u * v) = star (τ.positiveMap (u * star v)) := by
    rw [← map_star,star_mul,star_star,τ.tracial]
  rw [dist_eq_norm,← map_sub,norm_sq_eq_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner]
  change (τ.positiveMap (star (v-u)*(v-u))).re ≤ _
  rw [star_sub,sub_mul,mul_sub,mul_sub,hu.1,hv.1,map_sub,map_sub,map_sub,
    τ.normalized,e,τ.tracial (star v) u]
  simp only [Complex.sub_re,Complex.one_re,Complex.star_def,Complex.conj_re] at *
  linarith

variable (u : ℕ → unitary A) (C : ℝ)
  (h : ∀ n, ‖τ.positiveMap ((u (n+1)).val * star (u n).val) - 1‖ ≤ C * (1/2:ℝ)^n)

include h

theorem decay (n : ℕ) :
    dist (J (u n).val) (J (u (n+1)).val) ≤ Real.sqrt (2*C) * Real.sqrt (1/2) ^ n := by
  have e := (gap τ (u (n+1)).property (u n).property).trans
    (mul_le_mul_of_nonneg_left (h n) (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_assoc] at e
  have hc : 0 ≤ 2*C := mul_nonneg (by norm_num) (by
    simpa using (norm_nonneg _).trans (h 0))
  have hp : Real.sqrt ((1/2:ℝ)^n) = Real.sqrt (1/2)^n := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (1/2)^n),← pow_mul,mul_comm n,
      pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  simpa only [Real.sqrt_sq dist_nonneg,Real.sqrt_mul hc,hp]
    using Real.sqrt_le_sqrt e

theorem cauchy : CauchySeq (fun n => J (u n).val) :=
  cauchySeq_of_le_geometric _ _ (by rw [Real.sqrt_lt' (by norm_num)]; norm_num : Real.sqrt (1/2) < 1) (decay τ u C h)

theorem initial {v : A} (hv : Tendsto (fun n => J (u n).val) atTop (𝓝 (J v))) :
    dist (J (u 0).val) (J v) ≤ Real.sqrt (2*C) / (1 - Real.sqrt (1/2)) :=
  dist_le_of_le_geometric_of_tendsto₀ _ _ (by rw [Real.sqrt_lt' (by norm_num)]; norm_num : Real.sqrt (1/2) < 1)
    (decay τ u C h) hv

end
end Microstates.DyadicTrace
