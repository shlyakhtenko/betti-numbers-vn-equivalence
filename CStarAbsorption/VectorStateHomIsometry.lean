import CStarAbsorption.VectorStateHomNormal

/-! State-preserving homomorphisms preserve the vector L2 distance. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem vectorStateHom_norm (N : StarSubalgebra ℂ (K →L[ℂ] K)) (ξ : K) (Ω : H)
    (g : N →⋆ₐ[ℂ] (H →L[ℂ] H))
    (htrace : ∀ a, inner ℂ Ω (g a Ω) = inner ℂ ξ (a.val ξ)) (a : N) :
    ‖g a Ω‖ = ‖a.val ξ‖ := by
  have h := htrace (star a * a)
  change inner ℂ Ω (g (star a * a) Ω) = inner ℂ ξ ((star a.val * a.val) ξ) at h
  simp only [map_mul, map_star, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] at h
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), h]

theorem vectorStateHom_dist (N : StarSubalgebra ℂ (K →L[ℂ] K)) (ξ : K) (Ω : H)
    (g : N →⋆ₐ[ℂ] (H →L[ℂ] H))
    (htrace : ∀ a, inner ℂ Ω (g a Ω) = inner ℂ ξ (a.val ξ)) (a b : N) :
    dist (g a Ω) (g b Ω) = dist (a.val ξ) (b.val ξ) := by
  simpa only [dist_eq_norm, map_sub, ContinuousLinearMap.sub_apply] using
    vectorStateHom_norm N ξ Ω g htrace (a - b)

theorem vectorStateHom_tendsto {I : Type*} (l : Filter I)
    (N : StarSubalgebra ℂ (K →L[ℂ] K)) (ξ : K) (Ω : H)
    (g : N →⋆ₐ[ℂ] (H →L[ℂ] H))
    (htrace : ∀ a, inner ℂ Ω (g a Ω) = inner ℂ ξ (a.val ξ))
    (T : I → N) (S : N)
    (hlim : Tendsto (fun n => (T n).val ξ) l (𝓝 (S.val ξ))) :
    Tendsto (fun n => g (T n) Ω) l (𝓝 (g S Ω)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  simpa only [vectorStateHom_dist N ξ Ω g htrace] using Metric.tendsto_nhds.mp hlim ε hε

theorem vectorStateHom_cauchy_iff (N : StarSubalgebra ℂ (K →L[ℂ] K)) (ξ : K) (Ω : H)
    (g : N →⋆ₐ[ℂ] (H →L[ℂ] H))
    (htrace : ∀ a, inner ℂ Ω (g a Ω) = inner ℂ ξ (a.val ξ)) (T : ℕ → N) :
    CauchySeq (fun n => g (T n) Ω) ↔ CauchySeq (fun n => (T n).val ξ) := by
  simp only [Metric.cauchySeq_iff, vectorStateHom_dist N ξ Ω g htrace]

end CStarAbsorption
