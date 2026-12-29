import Microstates.ForestRoot
import Microstates.ForestCharge

namespace Microstates.RootCharge
open MeasureTheory Examples Set ForestRoot
open scoped ENNReal
variable {Ω G : Type} [MeasurableSpace Ω] [Countable G] [Group G]
    (a : CutAction.Data G Ω) [IsProbabilityMeasure a.μ]
    (T : Ω → SimpleGraph G) (ht : ∀ ω, (T ω).IsTree)
    (hm : ∀ x y, MeasurableSet {ω | (T ω).Adj x y})
    (hc : ∀ ω x y k, (T (a.act k ω)).Adj x y ↔ (T ω).Adj (x*k) (y*k))
    {d : Ω → G → ℕ} (dm : ∀ x, Measurable (fun ω => d ω x))
    (dc : ∀ ω x k, d (a.act k ω) x = d ω (x*k)) (s : Descent.Step a T d)

include ht hm hc dm dc in
theorem oriented (h : Vanishes G) (L : Ω → G → G → Prop)
    (lm : ∀ x y, MeasurableSet {ω | L ω x y})
    (lc : ∀ ω x y k, L (a.act k ω) x y ↔ L ω (x*k) (y*k))
    (la : ∀ ω x y, L ω x y → ¬ L ω y x) (x y : G) :
    a.μ {ω | (T ω).Adj x y ∧ root s ω x ≠ root s ω y ∧ L ω x y} ≤
      a.μ {ω | d ω 1 = 0} := by
  let A := fun ω x y => d ω x ≠ 0 ∧ s.next ω x = y
  let B := fun ω x y => (T ω).Adj x y ∧ root s ω x ≠ root s ω y ∧ L ω x y
  have bm (u v) : MeasurableSet {ω | B ω u v} := by
    have e : {ω | root s ω u = root s ω v} =
        ⋃ z, {ω | root s ω u = z} ∩ {ω | root s ω v = z} := by
      ext ω
      simp [eq_comm]
    have me : MeasurableSet {ω | root s ω u = root s ω v} := by
      rw [e]
      exact MeasurableSet.iUnion fun z =>
        (ForestRoot.measurable s dm u z).inter (ForestRoot.measurable s dm v z)
    exact (hm u v).inter (me.compl.inter (lm u v))
  have bc (ω u v k) : B (a.act k ω) u v ↔ B ω (u*k) (v*k) := by
    simp only [B,hc,lc,← ForestRoot.shift s dc,ne_eq,mul_left_inj]
  have keeps (ω u v) (e : A ω u v) : root s ω u = root s ω v :=
    e.2 ▸ (same s ω u).symm
  have hb := ForestCharge.extra a T ht hm hc A B
    (fun u v => (measurableSet_eq_fun (dm u) (measurable_const (a := 0))).compl.inter
      (s.measurable u v)) bm
    (by intro ω u v k; simp only [A,dc,← s.shift,mul_left_inj]) bc
    (by
      rintro ω u v ⟨hd,rfl⟩
      refine ⟨(s.lower ω u hd).1,fun e => ?_⟩
      have hh := (s.lower ω _ e.1).2
      rw [e.2] at hh
      exact (lt_asymm hh (s.lower ω u hd).2))
    (fun ω u v e => ⟨e.1,fun b => la ω u v e.2.2 b.2.2,
      fun b => e.2.1 (keeps ω u v b),fun b => e.2.1 (keeps ω v u b).symm⟩)
    (fun _ _ _ _ u v => u.2.symm.trans v.2) h
  have he : a.act x ⁻¹' {ω | B ω 1 (y*x⁻¹)} = {ω | B ω x y} := by
    ext ω
    simp only [mem_preimage,mem_setOf_eq,bc,one_mul,inv_mul_cancel_right]
  change a.μ {ω | B ω x y} ≤ _
  rw [← he,(a.preserves x).measure_preimage (bm _ _).nullMeasurableSet]
  exact (ENNReal.le_tsum (f := fun z => a.μ {ω | B ω 1 z}) (y*x⁻¹)).trans
    (hb.trans (measure_mono fun ω e => by
      by_contra hn
      exact e ⟨_,hn,rfl⟩))

end Microstates.RootCharge
