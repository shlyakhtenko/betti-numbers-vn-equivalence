import Microstates.JacobianScore
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

namespace Microstates.ScoreRegularity
open JacobianScore JacobianProjection JacobianSecant JacobianExpectation
open TracialAction MeasureTheory Filter Set FisherCut
open scoped ComplexOrder Topology
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) {n : ℕ} (X S : Fin n → A)

omit [PartialOrder A] [StarOrderedRing A] in
theorem section_exists {t : ℝ} {a : A} (ha : a ∈ algebra X S t) :
    ∃ f : ℝ → A, Continuous f ∧ f t = a ∧ ∀ u, f u ∈ algebra X S u := by
  unfold algebra at ha
  induction ha using StarAlgebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    refine ⟨fun u => noisy X S u i,?_,rfl,fun u =>
      StarAlgebra.subset_adjoin ℂ (range (noisy X S u)) (mem_range_self i)⟩
    simp only [noisy,level,Pi.add_apply,Pi.smul_apply]
    fun_prop
  | algebraMap r =>
    exact ⟨fun _ => algebraMap ℂ A r,continuous_const,rfl,fun u => (algebra X S u).algebraMap_mem r⟩
  | star _ _ h =>
    obtain ⟨f,hf,rfl,he⟩ := h
    exact ⟨fun u => star (f u),hf.star,rfl,fun u => star_mem (he u)⟩
  | add _ _ _ _ h k =>
    obtain ⟨f,hf,rfl,he⟩ := h
    obtain ⟨g,hg,rfl,hg'⟩ := k
    exact ⟨fun u => f u + g u,hf.add hg,rfl,fun u => add_mem (he u) (hg' u)⟩
  | mul _ _ _ _ h k =>
    obtain ⟨f,hf,rfl,he⟩ := h
    obtain ⟨g,hg,rfl,hg'⟩ := k
    exact ⟨fun u => f u * g u,hf.mul hg,rfl,fun u => mul_mem (he u) (hg' u)⟩

theorem distance (v : φ.GNS) :
    UpperSemicontinuous (fun u => ‖v - (space φ (algebra X S u)).starProjection v‖) := by
  intro t b hb
  have ex : ∃ a ∈ algebra X S t, ‖v - embed φ a‖ < b := by
    by_contra! h
    have sub : (space φ (algebra X S t) : Set φ.GNS) ⊆ {w | b ≤ ‖v - w‖} := by
      apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
      rintro _ ⟨a,ha,rfl⟩
      exact h a ha
    exact hb.not_ge (sub ((space φ (algebra X S t)).starProjection_apply_mem v))
  obtain ⟨a,ha,hd⟩ := ex
  obtain ⟨f,hf,rfl,he⟩ := section_exists X S ha
  have hc : Continuous (fun x => embed φ (f x)) := by
    have e : (fun x => embed φ (f x)) = fun x => JacobianAction.L φ (f x) (embed φ 1) := by
      ext x
      rw [JacobianAction.left,mul_one]
    rw [e]
    fun_prop
  filter_upwards [((continuous_const.sub hc).norm.continuousAt (x := t)).eventually
    (gt_mem_nhds hd)] with u hu
  rw [Submodule.starProjection_minimal]
  exact lt_of_le_of_lt (ciInf_le (⟨0,by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩)
    (⟨embed φ (f u),JacobianProjection.mem φ _ (he u)⟩ : space φ (algebra X S u))) hu

theorem component (v : φ.GNS) :
    Measurable (fun u => ‖(space φ (algebra X S u)).starProjection v‖^2) := by
  have e (u : ℝ) : ‖(space φ (algebra X S u)).starProjection v‖^2 =
      ‖v‖^2 - ‖v - (space φ (algebra X S u)).starProjection v‖^2 := by
    have h := Submodule.norm_sq_eq_add_norm_sq_starProjection v (space φ (algebra X S u))
    rw [Submodule.starProjection_orthogonal_val] at h
    linarith
  simp_rw [e]
  exact measurable_const.sub ((distance φ X S v).measurable.pow_const _)

theorem measurable : Measurable (score φ X S) := by
  unfold score
  simp_rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.measurable_fun_sum _ (fun i _ => component φ X S (embed φ (S i)))

theorem integrable (T : ℝ) : IntegrableOn (score φ X S) (Ioc 0 T) := by
  apply (integrable_const (μ := volume.restrict (Ioc 0 T)) (‖lift φ S‖^2)).mono'
    (measurable φ X S).aestronglyMeasurable
  refine Eventually.of_forall fun u => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ score φ X S u from sq_nonneg _)]
  exact JacobianScore.upper φ X S u

end
end Microstates.ScoreRegularity
