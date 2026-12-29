import Microstates.UnitaryLimit

namespace Microstates.TraceSequence
open CStarAbsorption Filter
open scoped ComplexOrder Topology InnerProductSpace
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

structure Converges (f : ℕ → A) (x : A) : Prop where
  bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ n, ‖f n‖ ≤ R
  limit : Tendsto (fun n => J (f n)) atTop (𝓝 (J x))

variable {τ} {f g : ℕ → A} {x y : A}

theorem const (τ : FaithfulTracialState A) (x : A) : Converges τ (fun _ => x) x :=
  ⟨⟨‖x‖,norm_nonneg _,fun _ => le_rfl⟩,tendsto_const_nhds⟩

theorem Converges.adj (h : Converges τ f x) : Converges τ (fun n => star (f n)) (star x) := by
  refine ⟨?_,UnitaryLimit.adjoint τ h.limit⟩
  simpa only [norm_star] using h.bound

theorem Converges.add (h : Converges τ f x) (k : Converges τ g y) :
    Converges τ (fun n => f n + g n) (x+y) := by
  obtain ⟨r,hr,hf⟩ := h.bound
  obtain ⟨s,hs,hg⟩ := k.bound
  refine ⟨⟨r+s,add_nonneg hr hs,fun n => (norm_add_le _ _).trans (add_le_add (hf n) (hg n))⟩,?_⟩
  simpa only [map_add] using h.limit.add k.limit

theorem Converges.mul (h : Converges τ f x) (k : Converges τ g y) :
    Converges τ (fun n => f n * g n) (x*y) := by
  obtain ⟨r,hr,hf⟩ := h.bound
  obtain ⟨s,hs,hg⟩ := k.bound
  refine ⟨⟨r*s,mul_nonneg hr hs,fun n => (norm_mul_le _ _).trans
    (mul_le_mul (hf n) (hg n) (norm_nonneg _) hr)⟩,?_⟩
  have l : Tendsto (fun n => J (f n * (g n - y))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have e := (tendsto_iff_norm_sub_tendsto_zero.mp k.limit).const_mul r
    rw [mul_zero] at e
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) e
    rw [← map_sub,← traceHilbertRepresentation_inclusion]
    exact ((traceHilbertRepresentation τ (f n)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((traceHilbertRepresentation_norm τ _).le.trans (hf n)) (norm_nonneg _))
  have d := ((traceHilbertRight τ y).continuous.tendsto _).comp h.limit
  simpa only [Function.comp_def,traceHilbertRight_inclusion,zero_add,mul_sub,map_sub,sub_add_cancel]
    using l.add d

theorem Converges.smul (h : Converges τ f x) (z : ℂ) :
    Converges τ (fun n => z • f n) (z • x) := by
  obtain ⟨r,hr,hf⟩ := h.bound
  refine ⟨⟨‖z‖ * r,mul_nonneg (norm_nonneg _) hr,fun n => ?_⟩,?_⟩
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hf n) (norm_nonneg _)
  simpa only [map_smul] using (tendsto_const_nhds (x := z)).smul h.limit

theorem Converges.trace (h : Converges τ f x) :
    Tendsto (fun n => τ.positiveMap (f n)) atTop (𝓝 (τ.positiveMap x)) := by
  have d := (tendsto_const_nhds (x := J 1)).inner (𝕜 := ℂ) h.limit
  simpa only [traceHilbertInclusion_inner,star_one,one_mul] using d

end
end Microstates.TraceSequence
