import Microstates.TraceGraph

namespace Microstates.TraceGraphLimit
open CStarAbsorption Filter TraceGraph NormedSpace
open scoped ComplexOrder Topology
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {S : StarSubalgebra ℂ A} {f : S →⋆ₐ[ℂ] A}
    {x y : A}
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem pass {l : Filter I} [l.NeBot] {a b : I → A}
    (tr : ∀ z : S, τ.positiveMap (f z) = τ.positiveMap z.val)
    (h : ∀ i, Maps f (a i) (b i)) (hx : x ∈ S)
    (ha : Tendsto (fun i => J (a i)) l (𝓝 (J x)))
    (hb : Tendsto (fun i => J (b i)) l (𝓝 (J y))) : Maps f x y := by
  let z : S := ⟨x,hx⟩
  have hz : Maps f x (f z) := ⟨z,rfl,rfl⟩
  have e : Tendsto (fun i => J (b i)) l (𝓝 (J (f z))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [fun i => (h i).distance hz tr]
    exact tendsto_iff_dist_tendsto_zero.mp ha
  exact ⟨z,rfl,traceHilbertInclusion_injective _ (tendsto_nhds_unique e hb)⟩

theorem normLimit {l : Filter I} [l.NeBot] {a b : I → A}
    (tr : ∀ z : S, τ.positiveMap (f z) = τ.positiveMap z.val)
    (h : ∀ i, Maps f (a i) (b i)) (hx : x ∈ S)
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) : Maps f x y := by
  have c := traceHilbertInclusion_continuous _ (faithfulTraceOfState_continuous τ)
  exact pass tr h hx ((c.tendsto _).comp ha) ((c.tendsto _).comp hb)

theorem sum {a b : I → A} (s : Finset I)
    (h : ∀ i ∈ s, Maps f (a i) (b i)) : Maps f (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact TraceGraph.zero f
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem exponential (tr : ∀ z : S, τ.positiveMap (f z) = τ.positiveMap z.val)
    (h : Maps f x y) (hx : exp x ∈ S) : Maps f (exp x) (exp y) := by
  refine normLimit tr (fun s => sum s ?_) hx
    (exp_series_hasSum_exp' (𝕂 := ℂ) x) (exp_series_hasSum_exp' (𝕂 := ℂ) y)
  intro i hi
  clear hi
  have e : Maps f (x^i) (y^i) := by
    induction i with
    | zero => rw [pow_zero,pow_zero]; exact TraceGraph.one f
    | succ i ih => rw [pow_succ,pow_succ]; exact ih.mul h
  exact e.smul _

end
end Microstates.TraceGraphLimit
