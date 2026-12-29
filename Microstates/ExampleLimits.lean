import Microstates.Examples
import Mathlib.GroupTheory.FreeGroup.Reduce

namespace Microstates.ExampleLimits
open StageModel Examples LimitModels StageIdentification

variable (ρ : ∀ i j, i ≤ j → G i →* G j) [DirectedSystem G (ρ · · ·)]

theorem countable : Countable (DirectLimit G ρ) := by
  classical
  haveI : ∀ n, Countable (G n) := by
    intro n
    obtain ⟨I,hI,q,hq⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
      (StageFinite.stages n).1
    letI : Countable (FreeGroup I) := Function.Injective.countable FreeGroup.toWord_injective
    exact hq.countable
  let f : (Σ n, G n) → DirectLimit G ρ := fun x => stage ρ x.1 x.2
  have hf : Function.Surjective f := by
    intro x
    refine DirectLimit.induction ρ ?_ x
    exact fun i g => ⟨⟨i,g⟩,rfl⟩
  exact hf.countable

theorem shared [∀ n, Group.ResiduallyFinite (G n)]
    (icc : ∀ x : DirectLimit G ρ, x ≠ 1 → (FreeICC.conjugates x).Infinite)
    (factor : Nonempty (Iso (DirectLimit G ρ) (FreeGroup (Fin 2))))
    (zero : Vanishes (DirectLimit G ρ)) : Common (DirectLimit G ρ) := by
  letI := countable ρ
  exact common icc factor zero (LimitModels.lef ρ)

variable (σ : ∀ i j, i ≤ j → G i →* G j) [DirectedSystem G (σ · · ·)]

theorem assemble
    (l : Common (DirectLimit G ρ)) (g : Common (DirectLimit G σ))
    (onto : ∀ n, Function.Surjective (ρ n (n+1) (Nat.le_succ n)))
    (into : ∀ n, Function.Injective (σ n (n+1) (Nat.le_succ n)))
    (proper : ∀ n, ¬ Function.Surjective (σ n (n+1) (Nat.le_succ n)))
    (np : ¬ Presented (DirectLimit G ρ)) : TheoremBPrime :=
  ⟨DirectLimit G ρ,DirectLimit G σ,inferInstance,inferInstance,l,g,
    generated ρ onto,np,exhaustion σ into proper⟩

end Microstates.ExampleLimits
