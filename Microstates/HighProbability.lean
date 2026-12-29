import Microstates.UniformLift

/-! Finite tests on varying probability spaces, using outer measures of failures. -/
namespace Microstates.HighProbability
open MeasureTheory Filter Topology
variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (μ k)] {P Q : ∀ k, Ω k → Prop}

def holds (μ : ∀ k, Measure (Ω k)) (P : ∀ k, Ω k → Prop) : Prop :=
  Tendsto (fun k => (μ k).real {ω | ¬ P k ω}) atTop (𝓝 0)

theorem mono (hp : holds μ P) (h : ∀ᶠ k in atTop, ∀ ω, P k ω → Q k ω) : holds μ Q := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [h] with k hk
  exact measureReal_mono fun ω hω h' => hω (hk ω h')

theorem both (hp : holds μ P) (hq : holds μ Q) :
    holds μ (fun k ω => P k ω ∧ Q k ω) := by
  unfold holds at *
  have h := hp.add hq
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => measureReal_nonneg) fun k => ?_
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro ω hω
  exact or_iff_not_imp_left.mpr fun h' hq' => hω ⟨not_not.mp h',hq'⟩

theorem finite {ι : Type*} {s : Set ι} (hs : s.Finite) (F : ι → ∀ k, Ω k → Prop)
    (h : ∀ i ∈ s, holds μ (F i)) : holds μ (fun k ω => ∀ i ∈ s, F i k ω) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp [holds]
  | @insert i t hi ht ih =>
    refine mono (both (h i (by simp)) (ih fun j hj => h j (Set.mem_insert_of_mem i hj))) ?_
    exact Eventually.of_forall fun k ω hp => Set.forall_mem_insert.mpr hp

theorem majority (hp : holds μ P) : ∀ᶠ k in atTop, 1 / 2 < (μ k).real {ω | P k ω} := by
  unfold holds at hp
  filter_upwards [hp.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with k hk
  have h := measureReal_union_le (μ := μ k) {ω | P k ω} {ω | ¬ P k ω}
  rw [show {ω | P k ω} ∪ {ω | ¬ P k ω} = Set.univ from Set.union_compl_self _,probReal_univ] at h
  change (μ k).real {ω | ¬ P k ω} < 1 / 2 at hk
  linarith

end Microstates.HighProbability
