import CStarAbsorption.SeparatedPrefixes
import CStarAbsorption.CoordinateCounting
import Mathlib.Data.Fin.Tuple.Sort

/-! # Good tuples in arbitrary order and the exceptional nonfree count -/
namespace CStarAbsorption
variable {ι I J G : Type*} [Group G] {p : ℕ}

theorem lift_injective_of_reindex (z : I → G) (e : J ≃ I)
    (h : Function.Injective (FreeGroup.lift (z ∘ e))) :
    Function.Injective (FreeGroup.lift z) := by
  have he : (FreeGroup.lift (z ∘ e)).comp (FreeGroup.map e.symm) = FreeGroup.lift z := by
    apply FreeGroup.ext_hom
    intro i
    simp
  rw [← he]
  exact h.comp (FreeGroup.map_injective e.symm.injective)

theorem goodPrefixTuple_lift_injective
    (a b : ι) (hab : a ≠ b) (M : ℕ) (hM : 1 < M)
    (j : Fin (p + 1) → ℕ) (half : Fin (p + 1) → Bool)
    (hsmall : ∀ i, 2 ≤ j i)
    (hsep : ∀ i k, i ≠ k → j i + 2 ≤ j k ∨ j k + 2 ≤ j i) :
    Function.Injective (FreeGroup.lift (fun i =>
      cond (half i) (specialHalfPrefix a b M (j i)) (specialPrefix a b M (j i)))) := by
  let e := Tuple.sort j
  have hg (i : Fin p) : j (e i.castSucc) + 2 ≤ j (e i.succ) := by
    have hne : e i.castSucc ≠ e i.succ := by
      intro he
      have h := e.injective he
      exact (ne_of_lt (Fin.castSucc_lt_succ (i := i))) h
    have hs := hsep _ _ hne
    have hm := Tuple.monotone_sort j (Fin.castSucc_lt_succ (i := i)).le
    change j (e i.castSucc) ≤ j (e i.succ) at hm
    omega
  have h := specialSeparatedPrefixes_lift_injective a b hab M hM
    (j ∘ e) (half ∘ e) (hsmall (e 0)) hg
  exact lift_injective_of_reindex _ e h

theorem prefixTuple_free_of_no_bad (a b : ι) (hab : a ≠ b) (M m : ℕ) (hM : 1 < M)
    (x : Fin (p + 1) → Fin m × Bool)
    (hx : ¬ ∃ e : BadIndexWitness (p + 1), badIndexEvent e (fun i => (x i).1)) :
    Function.Injective (FreeGroup.lift (fun i =>
      cond (x i).2 (specialHalfPrefix a b M (x i).1.val)
        (specialPrefix a b M (x i).1.val))) := by
  obtain ⟨hsmall, hsep⟩ := (no_badIndexEvent_iff (fun i => (x i).1)).mp hx
  exact goodPrefixTuple_lift_injective a b hab M hM _ _ hsmall hsep

noncomputable def nonfreePrefixTuples (a b : ι) (M m k : ℕ) :
    Finset (Fin k → Fin m × Bool) := by
  classical
  exact Finset.univ.filter (fun x => ¬ Function.Injective (FreeGroup.lift (fun i =>
    cond (x i).2 (specialHalfPrefix a b M (x i).1.val)
      (specialPrefix a b M (x i).1.val))))

theorem card_nonfreePrefixTuples_le (a b : ι) (hab : a ≠ b) (M m : ℕ) (hM : 1 < M) :
    (nonfreePrefixTuples a b M m (p + 1)).card ≤
      ((2 * (p + 1) + 2 * (p + 1) ^ 2) * m ^ p) * 2 ^ (p + 1) := by
  classical
  apply le_trans (b := (Finset.univ.filter (fun x : Fin (p + 1) → Fin m × Bool =>
    ∃ e : BadIndexWitness (p + 1), badIndexEvent e (fun i => (x i).1))).card)
  · apply Finset.card_le_card
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hbad
    exact (Finset.mem_filter.mp hx).2 (prefixTuple_free_of_no_bad a b hab M m hM x hbad)
  · exact card_badPrefixTuples_le m

end CStarAbsorption
