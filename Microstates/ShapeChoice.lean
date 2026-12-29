import Mathlib.MeasureTheory.MeasurableSpace.Constructions

namespace Microstates.ShapeChoice

theorem select {Ω J : Type*} [MeasurableSpace Ω] [Countable J] [Nonempty J]
    (p : Ω → J → Prop) (hm : ∀ j, MeasurableSet {ω | p ω j}) (hex : ∀ ω, ∃ j, p ω j) :
    ∃ shape : Ω → J, (∀ ω, p ω (shape ω)) ∧ ∀ j, MeasurableSet {ω | shape ω = j} := by
  classical
  obtain ⟨q,hq⟩ := exists_surjective_nat J
  have h (ω) : ∃ n : ℕ, p ω (q n) := by
    obtain ⟨j,hj⟩ := hex ω
    obtain ⟨n,rfl⟩ := hq j
    exact ⟨n,hj⟩
  refine ⟨fun ω => q (Nat.find (h ω)),fun ω => Nat.find_spec (h ω),fun j => ?_⟩
  have m : Measurable (fun ω => Nat.find (h ω)) :=
    measurable_find (p := fun ω n => p ω (q n)) h (fun n => hm (q n))
  exact m (show MeasurableSet {n | q n = j} from Set.to_countable _ |>.measurableSet)

end Microstates.ShapeChoice
