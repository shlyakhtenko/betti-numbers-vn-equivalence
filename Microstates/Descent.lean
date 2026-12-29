import Microstates.CutAction
import Microstates.TreeRoute

namespace Microstates.Descent
open MeasureTheory Set
variable {G Ω : Type} [Group G] [Countable G] [MeasurableSpace Ω]
    (a : CutAction.Data G Ω) (T : Ω → SimpleGraph G) (d : Ω → G → ℕ)

structure Step where
  next : Ω → G → G
  measurable : ∀ x y, MeasurableSet {ω | next ω x = y}
  shift : ∀ ω x k, next (a.act k ω) x * k = next ω (x*k)
  fixed : ∀ ω x, d ω x = 0 → next ω x = x
  lower : ∀ ω x, d ω x ≠ 0 → (T ω).Adj x (next ω x) ∧ d ω (next ω x) < d ω x

theorem choose (hm : ∀ x y, MeasurableSet {ω | (T ω).Adj x y})
    (hc : ∀ ω x y k, (T (a.act k ω)).Adj x y ↔ (T ω).Adj (x*k) (y*k))
    (dm : ∀ x, Measurable (fun ω => d ω x))
    (dc : ∀ ω x k, d (a.act k ω) x = d ω (x*k))
    (dl : ∀ ω x, d ω x ≠ 0 → ∃ y, (T ω).Adj x y ∧ d ω y < d ω x) :
    Nonempty (Step a T d) := by
  let P := fun ω y => (d ω 1 = 0 ∧ y = 1) ∨ ((T ω).Adj 1 y ∧ d ω y < d ω 1)
  have hp (y) : MeasurableSet {ω | P ω y} :=
    ((measurableSet_eq_fun (dm 1) (measurable_const (a := 0))).inter
      (MeasurableSet.const (y = 1))).union ((hm 1 y).inter (measurableSet_lt (dm y) (dm 1)))
  have hex (ω) : ∃ y, P ω y := by
    by_cases h : d ω 1 = 0
    · exact ⟨1,Or.inl ⟨h,rfl⟩⟩
    obtain ⟨y,hy⟩ := dl ω 1 h
    exact ⟨y,Or.inr hy⟩
  obtain ⟨s,hs,hsm⟩ := ShapeChoice.select P hp hex
  have e (ω x) : (d ω x = 0 ∧ s (a.act x ω) = 1) ∨
      ((T ω).Adj x (s (a.act x ω)*x) ∧ d ω (s (a.act x ω)*x) < d ω x) := by
    simpa only [P,dc,hc,one_mul] using hs (a.act x ω)
  refine ⟨⟨fun ω x => s (a.act x ω)*x,?_,?_,?_,?_⟩⟩
  · intro x y
    simp only [← eq_mul_inv_iff_mul_eq]
    exact (a.preserves x).measurable (hsm _)
  · intro ω x k
    simp only [a.act_mul,mul_assoc]
  · intro ω x hx
    rcases e ω x with h|h
    · simp only [h.2,one_mul]
    · exact (Nat.not_lt_zero _ (hx ▸ h.2)).elim
  · intro ω x hx
    exact (e ω x).resolve_left (fun h => hx h.1)

end Microstates.Descent
