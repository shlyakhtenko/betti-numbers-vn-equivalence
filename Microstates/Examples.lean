import Microstates.Sofic
import Microstates.StageIdentification
import Microstates.StageCocycle
import Microstates.FreeICC
import Microstates.LimitStages
import Microstates.StageFinite

/-! Theorem B′ has no measured equivalence relation hypotheses. -/
namespace Microstates.Examples
open Complementation FreeComplements LocalModels StageIdentification StageModel
open LimitModels LimitStages

def Presented (G : Type) [Group G] : Prop :=
  ∃ (n : ℕ) (q : FreeGroup (Fin n) →* G) (s : Set (FreeGroup (Fin n))),
    Function.Surjective q ∧ s.Finite ∧ q.ker = Subgroup.normalClosure s

/-- Vanishing of reduced regular H¹, using uniform approximation on finite sets.
This formulation applies also to the infinitely generated example. -/
def Vanishes (G : Type) [Group G] : Prop :=
  ∀ c : G → GroupHilbert G, IsRegularCocycle c →
    ∀ s : Set G, s.Finite → ∀ ε : ℝ, 0 < ε → ∃ ξ : GroupHilbert G,
      ∀ g ∈ s, ‖c g - (leftRegular g ξ - ξ)‖ < ε

def Exhaustion (G : Type) [Group G] : Prop :=
  ∃ A : ℕ → Subgroup G, StrictMono A ∧ (⋃ n, (A n : Set G)) = Set.univ ∧
    ∀ n, Group.FG (A n) ∧ ∃ H : Subgroup (A n), H.FiniteIndex ∧
      ∃ I : Type, Nonempty (FreeGroup I ≃* H)

structure Common (G : Type) [Group G] : Prop where
  countable : Countable G
  icc : ∀ g : G, g ≠ 1 → (FreeICC.conjugates g).Infinite
  factor : Nonempty (Iso G (FreeGroup (Fin 2)))
  zero : Vanishes G
  lef : LEF G
  sofic : Sofic.IsSofic G

def Pair (Λ Γ : Type) [Group Λ] [Group Γ] : Prop :=
  Common Λ ∧ Common Γ ∧ Group.FG Λ ∧ ¬ Presented Λ ∧ Exhaustion Γ

def TheoremBPrime : Prop := ∃ (Λ Γ : Type) (_ : Group Λ) (_ : Group Γ), Pair Λ Γ

theorem common {G : Type} [Group G] [Countable G]
    (icc : ∀ g : G, g ≠ 1 → (FreeICC.conjugates g).Infinite)
    (factor : Nonempty (Iso G (FreeGroup (Fin 2)))) (zero : Vanishes G)
    (lef : LEF G) : Common G :=
  ⟨inferInstance,icc,factor,zero,lef,Sofic.of_lef lef⟩

variable (ρ : ∀ i j, i ≤ j → G i →* G j) [DirectedSystem G (ρ · · ·)]

theorem generated (h : ∀ n, Function.Surjective (ρ n (n+1) (Nat.le_succ n))) :
    Group.FG (DirectLimit G ρ) := by
  letI := (StageFinite.stages 0).1
  exact LimitStages.fg ρ h

theorem exhaustion (h : ∀ n, Function.Injective (ρ n (n+1) (Nat.le_succ n)))
    (p : ∀ n, ¬ Function.Surjective (ρ n (n+1) (Nat.le_succ n))) :
    Exhaustion (DirectLimit G ρ) := by
  refine ⟨fun n => (stage ρ n).range,strict ρ h p,LimitStages.union ρ,?_⟩
  intro n
  let e := MonoidHom.ofInjective (embedding ρ h n)
  obtain ⟨fg,H,_,hf,⟨u⟩⟩ := StageFinite.stages n
  letI := fg
  refine ⟨Group.fg_of_surjective e.surjective,H.map e.toMonoidHom,?_,_,
    ⟨u.trans (e.subgroupMap H)⟩⟩
  refine ⟨?_⟩
  exact (H.index_map_equiv e).trans_ne hf.index_ne_zero

end Microstates.Examples
