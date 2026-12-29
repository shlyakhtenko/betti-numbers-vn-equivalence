import Microstates.TreeMean
import Microstates.TreeablePair

namespace Microstates.RandomTree
open MeasureTheory Examples Treeability Set

/-- A random spanning tree whose law is invariant under right translations.
The probability space can be the space of trees itself. Only the individual
edge events need to be measurable. -/
def Treeable (G : Type) [Group G] : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (act : G → Ω → Ω) (T : Ω → SimpleGraph G),
    (∀ ω, act 1 ω = ω) ∧ (∀ g h ω, act (g*h) ω = act g (act h ω)) ∧
    (∀ g, MeasurePreserving (act g) μ μ) ∧
    (∀ ω, (T ω).IsTree) ∧ (∀ x y, MeasurableSet {ω | (T ω).Adj x y}) ∧
    (∀ ω x y k, (T (act k ω)).Adj x y ↔ (T ω).Adj (x*k) (y*k))

theorem criterion : Criterion Treeable := by
  intro G inst cg h tr
  cases finite_or_infinite G with
  | inl hf => exact TreeMean.finite_mean G
  | inr hi =>
    obtain ⟨Ω,m,μ,pr,act,T,one,mul,pres,ht,hm,hc⟩ := tr
    let a : CutAction.Data G Ω :=
      ⟨μ,act,one,mul,pres,fun _ => univ,fun _ => MeasurableSet.univ,
        fun _ => measure_univ,fun _ _ => rfl⟩
    letI : IsProbabilityMeasure a.μ := pr
    exact TreeMean.infinite_mean a T ht hm hc h

/-- Theorem B, including non-treeability of both examples. -/
theorem examples : TheoremB Treeable :=
  TreeablePair.conditional Treeable criterion

theorem numerical :
    ∃ (Λ Γ : Type) (_ : Group Λ) (_ : Group Γ), Pair Λ Γ ∧
      RestrictionBetti.beta Λ = 0 ∧ RestrictionBetti.beta Γ = 0 ∧
      ¬ Treeable Λ ∧ ¬ Treeable Γ := by
  obtain ⟨Λ,Γ,l,g,p,hl,hg⟩ := DirectPrime.numerical
  have exclude (G : Type) [Group G] (c : Common G) : ¬ Treeable G := by
    letI := c.countable
    exact fun t => nonamenable G c (criterion G c.zero t)
  exact ⟨Λ,Γ,l,g,p,hl,hg,exclude Λ p.1,exclude Γ p.2.1⟩

end Microstates.RandomTree
