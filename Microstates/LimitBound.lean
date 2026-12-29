import Microstates.RotationCauchy

namespace Microstates.LimitBound
open CStarAbsorption Filter
open scoped Topology ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem pass {K : Type} [Preorder K] [NeBot (atTop : Filter K)]
    {f g : K → A} {x y : A} {r : ℝ} (hf : Tendsto f atTop (𝓝 x))
    (hg : Tendsto g atTop (𝓝 y)) (h : ∀ k, ‖J (f k - g k)‖^2 ≤ r) :
    ‖J (x-y)‖^2 ≤ r := by
  have e := ((traceHilbertInclusion_continuous _
    (faithfulTraceOfState_continuous τ)).tendsto _).comp (hf.sub hg)
  exact le_of_tendsto (e.norm.pow 2) (Eventually.of_forall h)

theorem sqrt_bound {K : Type} [Preorder K] [NeBot (atTop : Filter K)]
    {f g : K → A} {x y : A} {r t s : ℝ} (hf : Tendsto f atTop (𝓝 x))
    (hg : Tendsto g atTop (𝓝 y)) (hr : 0 ≤ r) (ht : 0 < t) (hs : 0 ≤ s)
    (h : ∀ k, ‖J (f k - g k)‖^2 ≤ r*t^2*s) :
    ‖J (x-y)‖ ≤ Real.sqrt (r*s) * t := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hr hs)]
  exact (pass τ hf hg h).trans_eq (by ring)

theorem triangle {x a b : A} {C D t : ℝ}
    (ha : ‖J (x - Complex.I • a)‖ ≤ C * t) (hb : ‖J (a-b)‖ ≤ D * t) :
    ‖J (x - Complex.I • b)‖ ≤ (C+D) * t := by
  have e : x - Complex.I • b = x - Complex.I • a + Complex.I • (a-b) := by
    rw [smul_sub]; abel
  rw [add_mul,e,map_add,map_smul]
  refine (norm_add_le _ _).trans (add_le_add ha ?_)
  rwa [norm_smul,Complex.norm_I,one_mul]

end
end Microstates.LimitBound
