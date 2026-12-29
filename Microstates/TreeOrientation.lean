import Microstates.TreeLabels

namespace Microstates.TreeOrientation
open MeasureTheory Examples
open scoped ENNReal Classical
noncomputable section
variable {G Ω : Type} [Group G] [Countable G] [MeasurableSpace Ω]
    (a : CutAction.Data G Ω) [IsProbabilityMeasure a.μ] (T : Ω → SimpleGraph G)
    (ht : ∀ ω, (T ω).IsTree)
    (hm : ∀ x y, MeasurableSet {ω | (T ω).Adj x y})
    (hc : ∀ ω x y k, (T (a.act k ω)).Adj x y ↔ (T ω).Adj (x*k) (y*k))
    (E : Ω → G → G → Prop)
    (em : ∀ x y, MeasurableSet {ω | E ω x y})
    (ec : ∀ ω x y k, E (a.act k ω) x y ↔ E ω (x*k) (y*k))
    (ea : ∀ ω x y, E ω x y → (T ω).Adj x y ∧ ¬ E ω y x)

include ht hm hc em ec ea in
theorem outgoing (h : Vanishes G) :
    (∑' y, a.μ {ω | E ω 1 y}) ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let tag := fun g => if hg : g ∈ s then some (⟨g,hg⟩ : s) else none
  let L := fun ω x y => if E ω x y then tag (y*x⁻¹) else none
  have hl (x y : G) (i : Option (↥s)) : MeasurableSet {ω | L ω x y = i} := by
    have e : {ω | L ω x y = i} =
        ({ω | E ω x y} ∩ { _ω : Ω | tag (y*x⁻¹) = i}) ∪
        ({ω | E ω x y}ᶜ ∩ { _ω : Ω | (none : Option (↥s)) = i}) := by
      ext ω
      by_cases he : E ω x y <;> simp [L,he]
    rw [e]
    exact ((em x y).inter (MeasurableSet.const _)).union
      ((em x y).compl.inter (MeasurableSet.const _))
  have he (ω : Ω) (x y k : G) : L (a.act k ω) x y = L ω (x*k) (y*k) := by
    simp only [L,ec,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  rw [← Finset.sum_attach]
  refine TreeLabels.bound a T ht hm hc L hl he (fun i : ↥s => i.val⁻¹)
    (fun i => {ω | E ω 1 i.val}) (fun i => em 1 i.val) ?_ h
  intro i ω hi
  change E ω 1 i.val at hi
  obtain ⟨ha,hn⟩ := ea _ _ _ hi
  simp [L,tag,hi,ha,hn,i.property]

end
end Microstates.TreeOrientation
