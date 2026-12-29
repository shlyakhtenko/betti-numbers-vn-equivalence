import Microstates.Prime
import Microstates.MeanTransfer

/-! RandomTree.criterion supplies the amenability implication used in the upgrade. -/
namespace Microstates.Treeability
open Examples

/-- Amenability via a left invariant mean on bounded real functions. -/
def Amenable (G : Type) [Group G] : Prop := Nonempty (InvariantMean.Mean G)

theorem nonamenable (G : Type) [Group G] (h : Common G) : ¬ Amenable G := by
  obtain ⟨p⟩ := h.factor
  exact MeanTransfer.nonamenable p

variable (Treeable : ∀ G : Type, [Group G] → Prop)

/-- The implication used on p. 17, proved for invariant random trees in RandomTree. -/
def Criterion : Prop :=
  ∀ (G : Type) [Group G] [Countable G], Vanishes G → Treeable G → Amenable G

def TheoremB : Prop :=
  ∃ (Λ Γ : Type) (_ : Group Λ) (_ : Group Γ), Pair Λ Γ ∧ ¬ Treeable Λ ∧ ¬ Treeable Γ

theorem upgrade (criterion : Criterion Treeable)
    (b : ExistsPair) : TheoremB Treeable := by
  obtain ⟨Λ,Γ,l,g,p⟩ := b
  have exclude (G : Type) [Group G] (h : Common G) : ¬ Treeable G := by
    letI := h.countable
    exact fun t => nonamenable G h (criterion G h.zero t)
  exact ⟨Λ,Γ,l,g,p,exclude Λ p.1,exclude Γ p.2.1⟩

theorem from_connecting (criterion : Criterion Treeable)
    (connecting : ConnectingResult.Statement) (inv : Presentation.Invariance) :
    TheoremB Treeable :=
  upgrade Treeable criterion (Prime.pair connecting inv)

end Microstates.Treeability
