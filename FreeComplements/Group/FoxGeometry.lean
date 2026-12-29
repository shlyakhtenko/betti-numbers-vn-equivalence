import FreeComplements.Group.Fox
import Mathlib.GroupTheory.FreeGroup.Reduce

namespace FreeComplements
variable {I : Type*} [DecidableEq I]

theorem reduced_prefix_injective (L : List (I × Bool)) (hL : FreeGroup.IsReduced L) :
    Function.Injective (fun i : Fin (L.length + 1) => FreeGroup.mk (L.take i.val)) := by
  intro i j hij
  have he := congrArg FreeGroup.toWord hij
  simp only [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq (List.IsChain.take hL i.val),
    FreeGroup.IsReduced.reduce_eq (List.IsChain.take hL j.val)] at he
  have hl := congrArg List.length he
  simp only [List.length_take] at hl
  apply Fin.ext
  omega

def foxEndpointIndex (L : List (I × Bool)) (i : Fin L.length) : Fin (L.length + 1) :=
  ⟨if L[i.val].2 then i.val else i.val + 1, by split <;> omega⟩

omit [DecidableEq I] in
theorem foxEndpointIndex_ne_of_lt (L : List (I × Bool)) (hL : FreeGroup.IsReduced L)
    (i j : Fin L.length) (hij : i.val < j.val) (hgen : L[i.val].1 = L[j.val].1) :
    foxEndpointIndex L i ≠ foxEndpointIndex L j := by
  intro he
  have hv := congrArg Fin.val he
  change (if L[i.val].2 then i.val else i.val + 1) =
    (if L[j.val].2 then j.val else j.val + 1) at hv
  cases hi : L[i.val].2 <;> cases hj : L[j.val].2 <;> simp only [hi, hj, Bool.false_eq_true, ↓reduceIte] at hv
  all_goals try omega
  have hadj : i.val + 1 < L.length := by omega
  have hr := List.isChain_iff_getElem.mp hL i.val hadj
  simp only [hv] at hr
  have hb := hr hgen
  simp only [hi, hj, Bool.false_eq_true] at hb

omit [DecidableEq I] in
theorem foxEndpointIndex_eq_iff (L : List (I × Bool)) (hL : FreeGroup.IsReduced L)
    (i j : Fin L.length) (hgen : L[i.val].1 = L[j.val].1) :
    foxEndpointIndex L i = foxEndpointIndex L j ↔ i = j := by
  constructor
  · intro he
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact False.elim (foxEndpointIndex_ne_of_lt L hL i j h hgen he)
    · exact Fin.ext h
    · exact False.elim (foxEndpointIndex_ne_of_lt L hL j i h hgen.symm he.symm)
  · rintro rfl
    rfl

def foxEndpoint (L : List (I × Bool)) (i : Fin L.length) : FreeGroup I :=
  FreeGroup.mk (L.take (foxEndpointIndex L i).val)

theorem foxEndpoint_eq_iff (L : List (I × Bool)) (hL : FreeGroup.IsReduced L)
    (i j : Fin L.length) (hgen : L[i.val].1 = L[j.val].1) :
    foxEndpoint L i = foxEndpoint L j ↔ i = j := by
  change FreeGroup.mk (L.take (foxEndpointIndex L i).val) =
    FreeGroup.mk (L.take (foxEndpointIndex L j).val) ↔ i = j
  rw [(reduced_prefix_injective L hL).eq_iff]
  exact foxEndpointIndex_eq_iff L hL i j hgen

end FreeComplements
