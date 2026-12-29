import Microstates.Descent

namespace Microstates.ForestRoot
open MeasureTheory Set Descent
variable {G Ω : Type} [Group G] [Countable G] [MeasurableSpace Ω]
    {a : CutAction.Data G Ω} {T : Ω → SimpleGraph G} {d : Ω → G → ℕ}
    (s : Step a T d)

def root (ω : Ω) (x : G) := (s.next ω)^[d ω x] x

omit [Countable G] in
theorem stable (ω : Ω) (x : G) (n : ℕ) (hn : d ω x ≤ n) :
    (s.next ω)^[n] x = root s ω x := by
  have h0 (m : ℕ) (z : G) (hz : d ω z ≤ m) : d ω ((s.next ω)^[m] z) = 0 := by
    induction m generalizing z with
    | zero => exact Nat.eq_zero_of_le_zero hz
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      apply ih
      by_cases h : d ω z = 0
      · rw [s.fixed ω z h,h]
        exact Nat.zero_le _
      have := (s.lower ω z h).2
      omega
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [Function.iterate_succ_apply',s.fixed _ _ (h0 n x hn),ih]

omit [Countable G] in
theorem same (ω : Ω) (x : G) : root s ω (s.next ω x) = root s ω x := by
  by_cases h : d ω x = 0
  · rw [s.fixed ω x h]
  have hl := (s.lower ω x h).2
  exact (stable s ω _ (d ω x) hl.le).symm.trans
    ((Function.iterate_succ_apply (s.next ω) (d ω x) x).symm.trans (stable s ω x _ (Nat.le_succ _)))

theorem measurable_iterate (n : ℕ) (x y : G) :
    MeasurableSet {ω | (s.next ω)^[n] x = y} := by
  induction n generalizing x with
  | zero => exact MeasurableSet.const (x = y)
  | succ n ih =>
    have e : {ω | (s.next ω)^[n+1] x = y} =
        ⋃ z, {ω | s.next ω x = z} ∩ {ω | (s.next ω)^[n] z = y} := by
      ext ω
      simp [Function.iterate_succ_apply]
    rw [e]
    exact MeasurableSet.iUnion fun z => (s.measurable x z).inter (ih z)

theorem measurable (dm : ∀ x, Measurable (fun ω => d ω x)) (x y : G) :
    MeasurableSet {ω | root s ω x = y} := by
  have e : {ω | root s ω x = y} =
      ⋃ n, {ω | d ω x = n} ∩ {ω | (s.next ω)^[n] x = y} := by
    ext ω
    simp [root]
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_eq_fun (dm x) measurable_const).inter (measurable_iterate s n x y)

omit [Countable G] in
theorem shift (dc : ∀ ω x k, d (a.act k ω) x = d ω (x*k)) (ω : Ω) (x k : G) :
    root s (a.act k ω) x * k = root s ω (x*k) := by
  have he : Function.Semiconj (fun y => y*k) (s.next (a.act k ω)) (s.next ω) :=
    fun y => s.shift ω y k
  unfold root
  rw [dc]
  exact he.iterate_right _ _

end Microstates.ForestRoot
