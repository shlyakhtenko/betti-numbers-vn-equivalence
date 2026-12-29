import Microstates.TreeOrientation

namespace Microstates.ForestCharge
open MeasureTheory Examples Set
open scoped ENNReal

variable {Ω G : Type} [MeasurableSpace Ω] [Countable G]

theorem budget (μ : Measure Ω) [IsProbabilityMeasure μ] (A B : G → Set Ω)
    (ha : ∀ y, MeasurableSet (A y)) (hb : ∀ y, MeasurableSet (B y))
    (hd : Pairwise (Function.onFun Disjoint A)) (he : ∀ y, Disjoint (A y) (B y))
    (ht : (∑' y, μ (A y ∪ B y)) ≤ 1) :
    (∑' y, μ (B y)) ≤ μ (⋃ y, A y)ᶜ := by
  have hu (y : G) : μ (A y ∪ B y) = μ (A y) + μ (B y) := measure_union (he y) (hb y)
  simp_rw [hu] at ht
  rw [ENNReal.tsum_add, ← measure_iUnion hd ha] at ht
  have hm := MeasurableSet.iUnion ha
  apply (ENNReal.add_le_add_iff_left (measure_ne_top μ (⋃ y, A y))).mp
  rwa [measure_add_measure_compl hm, measure_univ]

variable [Group G] (a : CutAction.Data G Ω) [IsProbabilityMeasure a.μ]
    (T : Ω → SimpleGraph G) (ht : ∀ ω, (T ω).IsTree)
    (hm : ∀ x y, MeasurableSet {ω | (T ω).Adj x y})
    (hc : ∀ ω x y k, (T (a.act k ω)).Adj x y ↔ (T ω).Adj (x*k) (y*k))
    (A B : Ω → G → G → Prop)
    (am : ∀ x y, MeasurableSet {ω | A ω x y}) (bm : ∀ x y, MeasurableSet {ω | B ω x y})
    (ac : ∀ ω x y k, A (a.act k ω) x y ↔ A ω (x*k) (y*k))
    (bc : ∀ ω x y k, B (a.act k ω) x y ↔ B ω (x*k) (y*k))
    (aa : ∀ ω x y, A ω x y → (T ω).Adj x y ∧ ¬ A ω y x)
    (ba : ∀ ω x y, B ω x y → (T ω).Adj x y ∧ ¬ B ω y x ∧ ¬ A ω x y ∧ ¬ A ω y x)
    (unique : ∀ ω x y z, A ω x y → A ω x z → y = z)

include ht hm hc am bm ac bc aa ba unique in
theorem extra (h : Vanishes G) :
    (∑' y, a.μ {ω | B ω 1 y}) ≤ a.μ {ω | ¬ ∃ y, A ω 1 y} := by
  have ho := TreeOrientation.outgoing a T ht hm hc (fun ω x y => A ω x y ∨ B ω x y)
    (fun x y => (am x y).union (bm x y)) (fun ω x y k => or_congr (ac ω x y k) (bc ω x y k))
    (by
      intro ω x y e
      rcases e with e|e
      · exact ⟨(aa ω x y e).1,fun hn => hn.elim (aa ω x y e).2 (fun b => (ba ω y x b).2.2.2 e)⟩
      · exact ⟨(ba ω x y e).1,fun hn => hn.elim (ba ω x y e).2.2.2 (ba ω x y e).2.1⟩) h
  have hb := budget a.μ (fun y => {ω | A ω 1 y}) (fun y => {ω | B ω 1 y})
    (am 1) (bm 1) (fun y z hyz => disjoint_left.mpr fun ω u v => hyz (unique ω 1 y z u v))
    (fun y => disjoint_left.mpr fun ω u v => (ba ω 1 y v).2.2.1 u) ho
  exact hb.trans (measure_mono fun ω hω ⟨y,hy⟩ => hω (mem_iUnion.mpr ⟨y,hy⟩))

end Microstates.ForestCharge
