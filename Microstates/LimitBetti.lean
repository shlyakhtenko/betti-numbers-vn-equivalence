import Microstates.RestrictionBetti
import Microstates.LimitCohomology

namespace Microstates.LimitBetti
open Passage Examples RestrictionBetti

theorem zero (r : ∀ n, Step n) (hr : ∀ n, agrees n (r n)) :
    beta (Limit r) = 0 :=
  vanishing.mpr (LimitCohomology.vanishes r hr)

theorem examples (b : TheoremBPrime) :
    ∃ (Λ Γ : Type) (_ : Group Λ) (_ : Group Γ),
      Pair Λ Γ ∧ beta Λ = 0 ∧ beta Γ = 0 := by
  obtain ⟨Λ,Γ,l,g,p⟩ := b
  exact ⟨Λ,Γ,l,g,p,vanishing.mpr p.1.zero,vanishing.mpr p.2.1.zero⟩

end Microstates.LimitBetti
