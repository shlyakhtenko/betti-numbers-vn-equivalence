import Microstates.StageImage
import Microstates.RestrictionClosure
import Microstates.Examples

namespace Microstates.LimitCohomology
open StageModel StageChain LimitModels Passage Examples Filter StageIdentification ChooseSystem
open scoped Classical
noncomputable section

theorem vanishes (r : ∀ n, Step n) (hr : ∀ n, agrees n (r n)) :
    Vanishes (Limit r) := by
  intro c hc s hs ε he
  letI := hs.fintype
  let y := fun i : s => i.val
  have hall (x : Limit r) : ∀ᶠ n in atTop, x ∈ (stage (maps r) n).range := by
    refine DirectLimit.induction (maps r) ?_ x
    intro i g
    filter_upwards [eventually_ge_atTop i] with n hn
    exact ⟨maps r i n hn g,(DirectLimit.eq_of_le (f := maps r) ⟨i,g⟩ n hn).symm⟩
  have h : ∀ᶠ n in atTop, ∀ i : s, y i ∈ (stage (maps r) n).range :=
    eventually_all.mpr fun i => hall (y i)
  have ht := RestrictionClosure.upper y
    (h.mono fun n hn => StageImage.bound r hr y n hn)
  obtain ⟨z,hz⟩ := RestrictionClosure.approximate y ht c hc he
  exact ⟨z,fun g hg => hz ⟨g,hg⟩⟩

end
end Microstates.LimitCohomology
