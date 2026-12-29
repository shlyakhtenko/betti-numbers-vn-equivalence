import Microstates.RouteValue
import Microstates.TreeConstraints

namespace Microstates.TreeLabels
open MeasureTheory RouteValue PathCoefficient Examples
open scoped ENNReal
noncomputable section

variable {G F Ω : Type} [Group G] [Fintype F] [MeasurableSpace Ω] [Countable G]
    (a : CutAction.Data G Ω) [IsProbabilityMeasure a.μ] (T : Ω → SimpleGraph G)
    (ht : ∀ ω, (T ω).IsTree)
    (hm : ∀ x y, MeasurableSet {ω | (T ω).Adj x y})
    (hc : ∀ ω x y k, (T (a.act k ω)).Adj x y ↔ (T ω).Adj (x*k) (y*k))
    (L : Ω → G → G → Option F)
    (hl : ∀ x y i, MeasurableSet {ω | L ω x y = i})
    (he : ∀ ω x y k, L (a.act k ω) x y = L ω (x*k) (y*k))
    (f : F → G) (S : F → Set Ω) (hs : ∀ i, MeasurableSet (S i))
    (ha : ∀ i ω, ω ∈ S i → (T ω).Adj 1 (f i)⁻¹ ∧
      L ω 1 (f i)⁻¹ = some i ∧ L ω (f i)⁻¹ 1 = none)
include ht hm hc hl he hs ha

theorem bound (h : Vanishes G) : (∑ i, a.μ (S i)) ≤ 1 := by
  let label := fun ω x y => (L ω x y,L ω y x)
  have lab (x y : G) (l : Option F × Option F) : MeasurableSet {ω | label ω x y = l} := by
    obtain ⟨i,j⟩ := l
    simp only [label,Prod.mk.injEq]
    exact (hl x y i).inter (hl y x j)
  choose shape valid meas using fun g : G =>
    TreeRoute.choose_route T label hm lab (fun ω => (ht ω).connected) 1 g⁻¹
  refine TreeConstraints.outgoing a f S hs shape meas (vector 1) (finite 1) h ?_ ?_
  · intro ω w
    let d := fun x y => RouteValue.read w x (L ω x y) - RouteValue.read w y (L ω y x)
    obtain ⟨p,hp⟩ := TreePotential.potential d 1 (ht ω) (fun x y _ => by simp [d])
    refine ⟨p,fun g k => ?_⟩
    have step (x y : G) (hxy : (T (a.act k ω)).Adj x y) :
        p (y*k) - p (x*k) = RouteValue.read w (x*k) (label (a.act k ω) x y).1 -
          RouteValue.read w (y*k) (label (a.act k ω) x y).2 := by
      simpa only [label,he,d] using hp _ _ ((hc ω x y k).mp hxy)
    simpa only [one_mul] using telescope T label _ w k p step _ _ _ (valid g (a.act k ω))
  · intro ω w i k hk
    let d := fun x y => RouteValue.read w x (L ω x y) - RouteValue.read w y (L ω y x)
    obtain ⟨p,hp⟩ := TreePotential.potential d 1 (ht ω) (fun x y _ => by simp [d])
    have step (x y : G) (hxy : (T (a.act k ω)).Adj x y) :
        p (y*k) - p (x*k) = RouteValue.read w (x*k) (label (a.act k ω) x y).1 -
          RouteValue.read w (y*k) (label (a.act k ω) x y).2 := by
      simpa only [label,he,d] using hp _ _ ((hc ω x y k).mp hxy)
    obtain ⟨hxy,hi,hj⟩ := ha i _ hk
    rw [telescope T label _ w k p step _ _ _ (valid (f i) (a.act k ω)),step _ _ hxy]
    simp [label,hi,hj,RouteValue.read]

end
end Microstates.TreeLabels
