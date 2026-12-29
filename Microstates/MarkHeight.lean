import Microstates.TreeRoute
import Microstates.CutAction

namespace Microstates.MarkHeight
open MeasureTheory Set
open scoped Classical
noncomputable section

variable {Ω G : Type} [MeasurableSpace Ω] [Group G] [Countable G]
    (a : CutAction.Data G Ω) (T : Ω → SimpleGraph G) (M : Ω → G → Prop)
    (hm : ∀ x y, MeasurableSet {ω | (T ω).Adj x y})
    (hc : ∀ ω x y k, (T (a.act k ω)).Adj x y ↔ (T ω).Adj (x*k) (y*k))
    (mm : ∀ x, MeasurableSet {ω | M ω x})
    (mc : ∀ ω x k, M (a.act k ω) x ↔ M ω (x*k))

def near (ω : Ω) : ℕ → G → Prop
  | 0, x => M ω x
  | n+1, x => near ω n x ∨ ∃ y, (T ω).Adj x y ∧ near ω n y

include hm mm in
theorem measurable_near (n : ℕ) (x : G) : MeasurableSet {ω | near T M ω n x} := by
  induction n generalizing x with
  | zero => exact mm x
  | succ n ih =>
    simp only [near, setOf_or, setOf_exists]
    exact (ih x).union (MeasurableSet.iUnion fun y => (hm x y).inter (ih y))

include hc mc in
theorem covariant (ω : Ω) (k : G) (n : ℕ) (x : G) :
    near T M (a.act k ω) n x ↔ near T M ω n (x*k) := by
  induction n generalizing x with
  | zero => exact mc ω x k
  | succ n ih =>
    simp only [near,ih,hc]
    exact or_congr Iff.rfl ((Equiv.mulRight k).surjective.exists (p := fun y => (T ω).Adj (x*k) y ∧ near T M ω n y)).symm

theorem reach (ω : Ω) (x y : G) (p : (T ω).Walk x y) (hy : M ω y) :
    ∃ n, near T M ω n x := by
  induction p with
  | nil => exact ⟨0,hy⟩
  | cons h _ ih =>
    obtain ⟨n,hn⟩ := ih hy
    exact ⟨n+1,Or.inr ⟨_,h,hn⟩⟩

def hit (ω : Ω) (x : G) (n : ℕ) := near T M ω n x ∨ ¬ ∃ y, M ω y

variable (ht : ∀ ω, (T ω).Connected)
include ht in
theorem exists_hit (ω : Ω) (x : G) : ∃ n, hit T M ω x n := by
  by_cases h : ∃ y, M ω y
  · obtain ⟨y,hy⟩ := h
    obtain ⟨p⟩ := (ht ω).preconnected x y
    obtain ⟨n,hn⟩ := reach T M ω x y p hy
    exact ⟨n,Or.inl hn⟩
  · exact ⟨0,Or.inr h⟩

def level (ht : ∀ ω, (T ω).Connected) (ω : Ω) (x : G) :=
  Nat.find (exists_hit T M ht ω x)

include hm mm in
theorem measurable_level (x : G) : Measurable (fun ω => level T M ht ω x) := by
  refine measurable_find (p := fun ω n => hit T M ω x n) (fun ω => exists_hit T M ht ω x) ?_
  intro n
  have h : MeasurableSet {ω | ∃ y, M ω y} := by
    rw [setOf_exists]
    exact MeasurableSet.iUnion mm
  exact (measurable_near T M hm mm n x).union h.compl

include hc mc in
theorem shift (ω : Ω) (x k : G) : level T M ht (a.act k ω) x = level T M ht ω (x*k) := by
  have e (n : ℕ) : hit T M (a.act k ω) x n ↔ hit T M ω (x*k) n := by
    simp only [hit,covariant a T M hc mc,mc]
    exact or_congr Iff.rfl (not_congr (Equiv.mulRight k).surjective.exists.symm)
  exact le_antisymm (Nat.find_min' _ ((e _).mpr (Nat.find_spec _)))
    (Nat.find_min' _ ((e _).mp (Nat.find_spec _)))

theorem zero (ω : Ω) (x : G) :
    level T M ht ω x = 0 ↔ M ω x ∨ ¬ ∃ y, M ω y := by
  exact Nat.find_eq_zero _

theorem lower (ω : Ω) (x : G) (h : level T M ht ω x ≠ 0) :
    ∃ y, (T ω).Adj x y ∧ level T M ht ω y < level T M ht ω x := by
  have hs : hit T M ω x (level T M ht ω x) := Nat.find_spec _
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [hn] at hs ⊢
  have bad (he : hit T M ω x n) : False := by
    have hb : level T M ht ω x ≤ n := Nat.find_min' _ he
    omega
  rcases hs with hnear|none
  · rw [near] at hnear
    rcases hnear with hx|⟨y,hy,he⟩
    · exact (bad (Or.inl hx)).elim
    · exact ⟨y,hy,Nat.lt_succ_of_le (Nat.find_min' _ (Or.inl he))⟩
  · exact (bad (Or.inr none)).elim

end
end Microstates.MarkHeight
