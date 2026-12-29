import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-! # Nonempty alternating signed power runs give nontrivial free words -/
namespace CStarAbsorption
variable {ι : Type*}

/-- The final natural number records length minus one, so every run is nonempty. -/
abbrev SignedRun (ι : Type*) := (ι × Bool) × ℕ

def runLetters (r : SignedRun ι) : List (ι × Bool) := List.replicate (r.2 + 1) r.1

def runWord (l : List (SignedRun ι)) : List (ι × Bool) := (l.map runLetters).flatten

theorem runLetters_reduced (r : SignedRun ι) : FreeGroup.IsReduced (runLetters r) :=
  List.isChain_replicate_of_rel _ (fun _ => rfl)

theorem runWord_reduced (l : List (SignedRun ι))
    (hl : l.IsChain (fun r s => r.1.1 ≠ s.1.1)) : FreeGroup.IsReduced (runWord l) := by
  change List.IsChain _ (l.map runLetters).flatten
  apply (List.isChain_flatten (by simp [List.mem_map, runLetters])).mpr
  constructor
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact runLetters_reduced r
  · rw [List.isChain_map]
    apply hl.imp
    intro r s hrs x hx y hy
    have hx' := List.mem_of_mem_getLast? hx
    have hy' := List.mem_of_mem_head? hy
    simp only [runLetters, List.mem_replicate] at hx' hy'
    rcases hx' with ⟨_, rfl⟩
    rcases hy' with ⟨_, rfl⟩
    exact fun he => False.elim (hrs he)

theorem runWord_length (l : List (SignedRun ι)) :
    (runWord l).length = (l.map (fun r => r.2 + 1)).sum := by
  simp only [runWord, List.length_flatten, List.map_map, Function.comp_def,
    runLetters, List.length_replicate]

theorem length_le_runWord_length (l : List (SignedRun ι)) :
    l.length ≤ (runWord l).length := by
  rw [runWord_length]
  induction l with
  | nil => simp
  | cons r l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem runWord_toWord [DecidableEq ι] (l : List (SignedRun ι))
    (hl : l.IsChain (fun r s => r.1.1 ≠ s.1.1)) :
    (FreeGroup.mk (runWord l)).toWord = runWord l := by
  rw [FreeGroup.toWord_mk, (runWord_reduced l hl).reduce_eq]

theorem runWord_norm [DecidableEq ι] (l : List (SignedRun ι))
    (hl : l.IsChain (fun r s => r.1.1 ≠ s.1.1)) :
    FreeGroup.norm (FreeGroup.mk (runWord l)) = (l.map (fun r => r.2 + 1)).sum := by
  rw [FreeGroup.norm, runWord_toWord l hl, runWord_length]

theorem runWord_ne_one (l : List (SignedRun ι)) (hne : l ≠ [])
    (hl : l.IsChain (fun r s => r.1.1 ≠ s.1.1)) :
    FreeGroup.mk (runWord l) ≠ 1 := by
  classical
  intro he
  have hw : runWord l = [] := by
    simpa only [runWord_toWord l hl, FreeGroup.toWord_one] using
      congrArg FreeGroup.toWord he
  have hlen := length_le_runWord_length l
  rw [hw, List.length_nil] at hlen
  exact hne (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen))

end CStarAbsorption
