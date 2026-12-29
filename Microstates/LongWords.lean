import Microstates.AmplifiedRange
import Microstates.WordSelection
import Microstates.WordRetraction

namespace Microstates.LongWords
open LocalWords WordCapture WordSelection LocalGram FreeComplements Complementation Filter
noncomputable section
local notation "W" => GroupHilbert G

theorem pair : Function.Injective (FreeGroup.lift (fun j : Bool => cond j a b)) := by
  have e : (fun j : Bool => cond j a b) = (fun j : Bool => if j then a else b) := by
    funext j
    cases j <;> rfl
  rw [e]
  exact WordRetraction.free

theorem supply {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∃ c, Good c ∧ small c ε ∧ ‖c (amplifyingWord a b m) - groupDelta 1‖ < ε := by
  filter_upwards [AmplifiedRange.small a b pair B LocalGram.mem selfadjoint injective he] with m hm
  obtain ⟨v,hv,ht⟩ := hm
  exact WordCapture.capture (amplifyingOperator a b m) (amplifyingWord a b m)
    (fun c hc hb => by rw [amplifyingWord_cocycle hc a b hb,amplifyingOperator_apply]) he hv ht

theorem single (ε : ℝ) (he : 0 < ε) :
    ∃ w c, Good c ∧ small c ε ∧ ‖c w - groupDelta 1‖ < ε := by
  obtain ⟨m,h⟩ := (supply he).exists
  exact ⟨amplifyingWord a b m,h⟩

theorem selection (ε : ℝ) (he : 0 < ε) :
    ∃ (w : Fin 3 → G) (c : Fin 3 → G → W), (∀ i, Good (c i)) ∧
      (∀ i, small (c i) ε) ∧ (∀ i, ‖c i (w i) - groupDelta 1‖ < ε) ∧
      ∀ i j, j < i → ‖c i (w j)‖ < ε :=
  WordSelection.three single ε he

end
end Microstates.LongWords
