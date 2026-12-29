import Microstates.FiniteChange

namespace Microstates.IntegralTail
open CStarAbsorption Filter InverseRotation DyadicMesh FiniteChange TraceDistance
open scoped ComplexOrder Topology
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {W : ℝ → StarSubalgebra ℂ A}
    {S : ℝ → I → A} {V : ℝ → A} {t : ℝ}
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem bound (law : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (hv : Adapted W V) (vn : ∀ s ≥ 0, V s ∈ unitary A)
    (ht : 0 < t) (w : ℝ → I → ℂ) (r : I → ℝ)
    (hw : ∀ i, ∀ s ∈ Set.Icc 0 t, ‖w s i‖^2 ≤ r i) (F : Finset I) (n : ℕ) :
    ‖J (original F S w V t n)‖^2 ≤ t * ∑ i ∈ F, r i := by
  classical
  have p := MeshSample.partition ht n
  have f := RotationCauchy.faithful τ
  unfold original
  rw [← RotationCauchy.sq,StepIsometry.integral_square F w f (IncrementLaw.increments f law)
    (fun s _ _ => (W s).one_mem) (fun s h _ => hv s h) p]
  refine (Finset.sum_le_sum (g := fun k => (mesh t n (k+1) - mesh t n k) *
      ∑ i ∈ F, r i) (fun k hk => mul_le_mul_of_nonneg_left ?_
      (sub_nonneg.mpr (p.mono (Nat.le_succ k))))).trans ?_
  · apply Finset.sum_le_sum
    intro i _
    rw [square_unitary f.one (vn _ (p.nonneg k)),
      square_unitary f.one (unitary A).one_mem,one_mul,mul_one]
    exact hw i _ ⟨p.nonneg k,p.le_end (Finset.mem_range.mp hk).le⟩
  · rw [← Finset.sum_mul,Finset.sum_range_sub,p.last,p.zero,sub_zero]

omit [PartialOrder A] [StarOrderedRing A] in
theorem subtract [DecidableEq I] (w : ℝ → I → ℂ) (n : ℕ)
    {F E : Finset I} (h : F ⊆ E) :
    original E S w V t n - original F S w V t n = original (E \ F) S w V t n := by
  unfold original StepIsometry.integral StepIsometry.slice
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => (eq_sub_of_add_eq (Finset.sum_sdiff h)).symm

theorem tail (law : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (hv : Adapted W V) (vn : ∀ s ≥ 0, V s ∈ unitary A)
    (ht : 0 < t) (w : ℝ → I → ℂ) (r : I → ℝ)
    (hw : ∀ i, ∀ s ∈ Set.Icc 0 t, ‖w s i‖^2 ≤ r i)
    {M : ℝ} (hr : HasSum r M) (F : Finset I) (n : ℕ) {x : A}
    (hl : Tendsto (fun E => original E S w V t n) atTop (𝓝 x)) :
    ‖J (x - original F S w V t n)‖^2 ≤ t * (M - ∑ i ∈ F, r i) := by
  classical
  have hc := traceHilbertInclusion_continuous _ (faithfulTraceOfState_continuous τ)
  have hd := ((hc.tendsto _).comp (hl.sub_const (original F S w V t n))).norm.pow 2
  have hm : Tendsto (fun E : Finset I => ∑ i ∈ E, r i) atTop (𝓝 M) := hr
  apply le_of_tendsto_of_tendsto hd ((hm.sub_const (∑ i ∈ F, r i)).const_mul t)
  filter_upwards [eventually_ge_atTop F] with E he
  dsimp only [Function.comp_apply]
  rw [subtract w n he, ← eq_sub_of_add_eq (Finset.sum_sdiff he (f := r))]
  exact bound τ law hv vn ht w r hw _ n

end
end Microstates.IntegralTail
