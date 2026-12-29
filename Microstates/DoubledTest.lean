import Microstates.PositiveRelators
import Microstates.FiniteTest

namespace Microstates.DoubledTest
open Complementation FreeComplements PositiveRelators RelatorSpace
attribute [local instance] Microstates.Regular.regularAction
variable {m : ℕ} {G : Type} [Group G] (q : FreeGroup (Fin m) →* G)
local notation "W" => PiLp 2 (fun _ : Fin (m+m) => GroupHilbert G)

theorem extend (x : W)
    (hx : PositiveRelators.inverse q x.ofLp)
    (c : G → GroupHilbert G) (hc : IsRegularCocycle c)
    (he : ∀ i, c (q (FreeGroup.of i)) = x (Fin.castAdd m i)) :
    x ∈ space (doubled q) ↑(doubled q).ker := by
  rw [mem_iff_fox]
  have ha (i : Fin (m+m)) : c (doubled q (FreeGroup.of i)) = x i := by
    cases i using Fin.addCases with
    | left j => rw [first,he]
    | right j =>
      rw [second,regularCocycle_inv hc,he]
      exact (hx j).symm
  intro w hw
  rw [← Cocycle.pullback_eq_fox _ _ ((Regular.cocycle_iff c).mpr hc) ha,
    show doubled q w = 1 from hw,regularCocycle_one hc]

def Tests (q : FreeGroup (Fin m) →* G) {k : ℕ} (r : Fin k → List (Fin (m+m))) : Prop :=
  (∀ i, doubled q (word (r i)) = 1) ∧ ∀ x : W,
    x ∈ space (doubled q) ↑(doubled q).ker ↔
    ∀ i, Cocycle.fox (doubled q) x.ofLp (word (r i)) = 0

theorem exists_tests (h : FiniteTest.HasFiniteTest q) :
    ∃ k : ℕ, ∃ r : Fin k → List (Fin (m+m)), Tests q r := by
  classical
  obtain ⟨s,hs,he⟩ := h
  let e := (Fintype.equivFin (↥s)).symm
  choose l hl hh using PositiveRelators.replace q (GroupHilbert G)
  let r := Fin.append (pair (m := m)) (fun i => l (e i).val)
  have hr (i) : doubled q (word (r i)) = 1 := by
    cases i using Fin.addCases with
    | left j => rw [show r _ = pair j from Fin.append_left _ _ j,pair_word]
    | right j =>
      simp only [r,Fin.append_right,hl]
      exact hs (e j).property
  refine ⟨_,r,hr,fun x => ⟨fun hx i => (mem_iff_fox _ _).mp hx _ (hr i),?_⟩⟩
  intro hx
  have hi : PositiveRelators.inverse q x.ofLp := by
    intro i
    apply (pair_fox q x.ofLp i).mp
    simpa only [r,Fin.append_left] using hx (Fin.castAdd (Fintype.card (↥s)) i)
  let y := WithLp.toLp 2 (fun i => x (Fin.castAdd m i))
  have hy : y ∈ space q ↑s := by
    rw [mem_iff_fox]
    intro w hw
    obtain ⟨i,hi'⟩ := e.surjective ⟨w,hw⟩
    have a := hx (Fin.natAdd m i)
    simp only [r,Fin.append_right,hi',hh w _ hi] at a
    exact a
  obtain ⟨c,⟨hc,hc'⟩,_⟩ := (he y).mp hy
  exact extend q x hi c hc hc'

end Microstates.DoubledTest
