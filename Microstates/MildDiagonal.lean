import Microstates.IntegralTail
import Microstates.ProjectedLimit

namespace Microstates.MildDiagonal
open CStarAbsorption Filter InverseRotation DyadicMesh FiniteChange TraceDistance
open scoped ComplexOrder Topology
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {W : ℝ → StarSubalgebra ℂ A}
    {S R U : ℝ → I → A} {V : ℝ → A} {t : ℝ}
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem select {H : Type} [NormedAddCommGroup H] (d : ℕ → ℕ → H)
    (h : ∀ k, Tendsto (d k) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (fun k => d k (n k)) atTop (𝓝 0) := by
  have hex (k : ℕ) : ∃ m, k ≤ m ∧ ‖d k m‖ < 1/((k:ℝ)+1) :=
    ((eventually_ge_atTop k).and ((h k).norm.eventually
      (gt_mem_nhds (by rw [norm_zero]; positivity : ‖(0:H)‖ < 1/((k:ℝ)+1))))).exists
  choose n hn hd using hex
  exact ⟨n,tendsto_atTop_mono hn tendsto_id,
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun k => (hd k).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

theorem meshZero (t : ℝ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ProjectedLimit.MeshZero (fun k => mesh t (n k)) (fun k => 2^(n k)) := by
  intro δ hδ
  have h : Tendsto (fun i : ℕ => t/(2:ℝ)^i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  filter_upwards [(h.comp hn).eventually (gt_mem_nhds hδ)] with k hk i _
  rw [DyadicMesh.length]
  exact hk

theorem diagonal [Countable I] (law : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (hv : Adapted W V) (vn : ∀ s ≥ 0, V s ∈ unitary A)
    (ht : 0 < t) (w : ℝ → I → ℂ) (r : I → ℝ)
    (hw : ∀ i, ∀ s ∈ Set.Icc 0 t, ‖w s i‖^2 ≤ r i)
    {M : ℝ} (hr : HasSum r M) (x : ℕ → A) (y : A)
    (hl : ∀ n, Tendsto (fun E => original E S w V t n) atTop (𝓝 (x n)))
    (hx : Tendsto (fun n => J (x n)) atTop (𝓝 (J y)))
    (hd : ∀ E, Tendsto (fun n => J (original E S w V t n - rotated E R w U V t n))
      atTop (𝓝 0)) :
    ∃ (F : ℕ → Finset I) (n : ℕ → ℕ), Tendsto F atTop atTop ∧ Tendsto n atTop atTop ∧
      Tendsto (fun k => square τ.positiveMap.toLinearMap
        (rotated (F k) R w U V t (n k) - y)) atTop (𝓝 0) := by
  obtain ⟨F,hF⟩ := exists_seq_tendsto (atTop : Filter (Finset I))
  obtain ⟨n,hn,h⟩ := select (fun k j => J
    (original (F k) S w V t j - rotated (F k) R w U V t j)) (fun k => hd (F k))
  refine ⟨F,n,hF,hn,?_⟩
  have hs : Tendsto (fun E : Finset I => ∑ i ∈ E, r i) atTop (𝓝 M) := hr
  have he := ((hs.comp hF).const_sub M).const_mul t
  rw [sub_self,mul_zero] at he
  have hb (k : ℕ) := IntegralTail.tail τ law hv vn ht w r hw hr (F k) (n k) (hl _)
  have ht' := (squeeze_zero (fun _ => sq_nonneg _) hb he).sqrt
  simp only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at ht'
  have e := (((hx.comp hn).sub (tendsto_zero_iff_norm_tendsto_zero.mpr ht')).sub h).sub_const (J y)
  simpa only [RotationCauchy.sq,map_sub,Function.comp_apply,sub_sub_cancel,sub_zero,sub_self,
    norm_zero,show (0:ℝ)^2 = 0 by norm_num] using e.norm.pow 2

end
end Microstates.MildDiagonal
