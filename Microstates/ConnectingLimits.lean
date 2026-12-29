import Microstates.FreshIso

namespace Microstates.ConnectingLimits
open StageIdentification Passage

theorem tracial :
    ∃ r s : ∀ n, Step n, (∀ n, quotient n (r n)) ∧ (∀ n, inclusion n (s n)) ∧
      Nonempty (Iso (Limit r) FreeTwo) ∧ Nonempty (Iso (Limit s) FreeTwo) := by
  obtain ⟨⟨init⟩,onto,into⟩ := ConnectingResult.criterion.mp FreshIso.connecting
  exact Passage.tracial init onto into

theorem both :
    ∃ r s : ∀ n, Step n, (∀ n, quotient n (r n)) ∧ (∀ n, inclusion n (s n)) ∧
      Nonempty (Alg (Limit r) ≃⋆ₐ[ℂ] Alg (Limit s)) ∧
      Nonempty (Alg (Limit s) ≃⋆ₐ[ℂ] Alg FreeTwo) := by
  obtain ⟨⟨init⟩,onto,into⟩ := ConnectingResult.criterion.mp FreshIso.connecting
  exact Passage.both init onto into

end Microstates.ConnectingLimits
