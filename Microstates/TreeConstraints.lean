import Microstates.PathBudget
import Microstates.TreeDivergence

namespace Microstates.TreeConstraints
open Complementation FreeComplements Examples Coboundary Blocks ContinuousLinearMap
  RangeTrace MatrixLimit MeasureTheory PathCoefficient
open scoped Classical ENNReal
noncomputable section
variable {G F Ω J : Type} [Group G] [Fintype F] [MeasurableSpace Ω] [Countable G] [Countable J]
    (a : CutAction.Data G Ω) [IsProbabilityMeasure a.μ] (f : F → G) (S : F → Set Ω)
    (hs : ∀ i, MeasurableSet (S i))
    (shape : G → Ω → J) (hm : ∀ g j, MeasurableSet {ω | shape g ω = j})
    (v : J → PiLp 2 (fun _ : F => GroupHilbert G))
    (hv : ∀ j, v j ∈ Submodule.span ℂ (basisSet F G))
local notation "HF" => PiLp 2 (fun _ : F => GroupHilbert G)

include hs hm hv in
theorem bound (h : Vanishes G)
    (integrate : ∀ ω (w : HF), ∃ p : G → ℂ, ∀ g x,
      evaluate v w (shape g (a.act x ω)) x = p (g⁻¹*x) - p x)
    (edge : ∀ ω (w : HF) i x, a.act x ω ∈ S i →
      evaluate v w (shape (f i) (a.act x ω)) x = w i x) :
    (Fintype.card F : ℝ≥0∞) ≤ (∑ i, a.μ (S i)ᶜ) + 1 := by
  by_contra! hb
  let D := boundary (FreeGroup.lift f)
  let P := fun i => PiLp.proj 2 (𝕜 := ℂ) (fun _ : F => GroupHilbert G) i
  let T : F ⊕ Unit → GroupHilbert G →L[ℂ] HF :=
    Sum.elim (fun i => adjoint (P i)) (fun _ => D)
  let A : F ⊕ Unit → Set Ω := Sum.elim (fun i => (S i)ᶜ) (fun _ => Set.univ)
  have ht : ∀ i g x, T i (rightRegularOperator g x) =
      diagMap F (rightRegularOperator g) (T i x) := by
    rintro (i|u) g x
    · change adjoint (P i) _ = Reducing.diag _ (adjoint (P i) x)
      simp only [P,adjoint_proj_apply,Reducing.diag_single]
    · exact Coboundary.intertwine _ _ (rightRegularOperator_mem_groupStarCentralizer g) x
  have ha : ∀ i, MeasurableSet (A i) := by
    rintro (i|u)
    · exact (hs i).compl
    · exact MeasurableSet.univ
  have hbudget : (∑' i, a.μ (A i)) < Fintype.card F := by
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    simpa [A,tsum_fintype] using hb
  obtain ⟨ω,w,hw,he,good,hbad⟩ := PathBudget.witness a T A ht ha shape hm v hv hbudget
  obtain ⟨p,hp⟩ := integrate ω w
  obtain ⟨b,hb',be⟩ := PathCoefficient.regular v hv w (fun g x => shape g (a.act x ω))
    good hbad p hp
  apply hw
  refine TreeDivergence.zero f h w (fun x => he (.inr ()) x (Set.mem_univ _)) b hb' ?_
  intro i x
  by_cases hi : a.act x ω ∈ S i
  · exact Or.inr ((be _ _).trans ((hp _ _).symm.trans (edge ω w i x hi)))
  · left
    have h0 := he (.inl i) x hi
    change inner ℂ (adjoint (P i) (groupDelta x)) w = 0 at h0
    rw [adjoint_inner_left, groupDelta_inner] at h0
    exact h0

include hs hm hv in
theorem outgoing (h : Vanishes G)
    (integrate : ∀ ω (w : HF), ∃ p : G → ℂ, ∀ g x,
      evaluate v w (shape g (a.act x ω)) x = p (g⁻¹*x) - p x)
    (edge : ∀ ω (w : HF) i x, a.act x ω ∈ S i →
      evaluate v w (shape (f i) (a.act x ω)) x = w i x) :
    (∑ i, a.μ (S i)) ≤ 1 := by
  have h0 := bound a f S hs shape hm v hv h integrate edge
  have e : (∑ i, a.μ (S i)ᶜ) + (∑ i, a.μ (S i)) = Fintype.card F := by
    rw [add_comm, ← Finset.sum_add_distrib]
    simp [fun i => measure_add_measure_compl (μ := a.μ) (hs i)]
  by_contra! h1
  have hf : (∑ i, a.μ (S i)ᶜ) ≠ ∞ := ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top _ _
  exact (not_lt_of_ge h0) ((ENNReal.add_lt_add_left hf h1).trans_eq e)

end
end Microstates.TreeConstraints
