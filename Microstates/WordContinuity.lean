import Microstates.ClippedModel
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

namespace Microstates.WordContinuity
open scoped ComplexOrder InnerProductSpace
open TracialAction Filter Topology MicrostateProfile
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A →ₚ[ℂ] ℂ} (htr : ∀ a b, φ (a*b) = φ (b*a)) {n : ℕ}
    {ι : Type*} {f : Filter ι} {R : ℝ}

include htr in
theorem mul {a b : ι → A} {x y : A}
    (ha : Tendsto (fun i => embed φ (a i)) f (𝓝 (embed φ x)))
    (hb : Tendsto (fun i => embed φ (b i)) f (𝓝 (embed φ y))) (hr : ∀ i, ‖a i‖ ≤ R) :
    Tendsto (fun i => embed φ (a i * b i)) f (𝓝 (embed φ (x*y))) := by
  have h₁ : Tendsto (fun i => embed φ (a i * y)) f (𝓝 (embed φ (x*y))) := by
    simpa only [Function.comp_def,right_embed φ htr] using
      (continuous_right φ y).continuousAt.tendsto.comp ha
  have h₂ : Tendsto (fun i => embed φ (a i * (b i-y))) f (𝓝 0) := by
    have ht : Tendsto (fun i => R * ‖embed φ (b i) - embed φ y‖) f (𝓝 0) := by
      simpa using (hb.sub (tendsto_const_nhds (x := embed φ y))).norm.const_mul R
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) ht
    rw [← left, ← map_sub]
    exact ((φ.gnsStarAlgHom (a i)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((NonUnitalStarAlgHom.norm_apply_le φ.gnsStarAlgHom _).trans (hr i)) (norm_nonneg _))
  simpa only [mul_sub,map_sub,sub_add_cancel,zero_add] using h₂.add h₁

include htr in
theorem words {Y : ι → Fin n → A} {X : Fin n → A}
    (hy : ∀ j, Tendsto (fun i => embed φ (Y i j)) f (𝓝 (embed φ (X j))))
    (hr : ∀ i j, ‖Y i j‖ ≤ R) (p : List (Fin n)) :
    Tendsto (fun i => embed φ (word (Y i) p)) f (𝓝 (embed φ (word X p))) := by
  induction p with
  | nil => exact tendsto_const_nhds
  | cons j p ih => exact mul htr (hy j) ih (fun i => hr i j)

include htr in
theorem moments {Y : ι → Fin n → A} {X : Fin n → A}
    (hy : ∀ j, Tendsto (fun i => embed φ (Y i j)) f (𝓝 (embed φ (X j))))
    (hr : ∀ i j, ‖Y i j‖ ≤ R) (p : List (Fin n)) :
    Tendsto (fun i => φ (word (Y i) p)) f (𝓝 (φ (word X p))) := by
  simpa only [RightAction.inner_embed,star_one,one_mul] using
    (tendsto_const_nhds (x := embed φ 1)).inner (𝕜 := ℂ) (words htr hy hr p)

end
end Microstates.WordContinuity
