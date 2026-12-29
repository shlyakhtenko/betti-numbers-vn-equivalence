import Microstates.TreePotential
import Microstates.ShapeChoice

namespace Microstates.TreeRoute
open SimpleGraph

variable {Ω G L : Type*} [MeasurableSpace Ω]
    (T : Ω → SimpleGraph G) (label : Ω → G → G → L)

/-- A finite walk recorded by successive vertices and edge labels. -/
def Valid (ω : Ω) (z : G) : G → List (G × L) → Prop
  | x, [] => x = z
  | x, (y,l) :: rest => (T ω).Adj x y ∧ label ω x y = l ∧ Valid ω z y rest

theorem exists_code (ω : Ω) {x z : G} (p : (T ω).Walk x z) :
    ∃ l, Valid T label ω z x l := by
  induction p with
  | nil => exact ⟨[],rfl⟩
  | @cons x y z h p ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨(y,label ω x y)::l,h,rfl,hl⟩

theorem measurable (ht : ∀ x y, MeasurableSet {ω | (T ω).Adj x y})
    (hl : ∀ x y l, MeasurableSet {ω | label ω x y = l}) (z x : G) (l : List (G × L)) :
    MeasurableSet {ω | Valid T label ω z x l} := by
  induction l generalizing x with
  | nil => simp only [Valid]; by_cases h : x = z <;> simp [h]
  | cons p l ih =>
    obtain ⟨y,i⟩ := p
    exact (ht x y).inter ((hl x y i).inter (ih y))

theorem choose_route [Countable G] [Countable L]
    (ht : ∀ x y, MeasurableSet {ω | (T ω).Adj x y})
    (hl : ∀ x y l, MeasurableSet {ω | label ω x y = l})
    (hc : ∀ ω, (T ω).Connected) (x z : G) :
    ∃ shape : Ω → List (G × L), (∀ ω, Valid T label ω z x (shape ω)) ∧
      ∀ j, MeasurableSet {ω | shape ω = j} := by
  refine ShapeChoice.select (fun ω => Valid T label ω z x)
    (measurable T label ht hl z x) ?_
  intro ω
  obtain ⟨p⟩ := (hc ω).preconnected x z
  exact exists_code T label ω p

end Microstates.TreeRoute
