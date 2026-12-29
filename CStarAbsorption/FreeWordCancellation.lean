import CStarAbsorption.BalancedWordSupport
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! # Deleting inverse pairs in free identity words -/
namespace CStarAbsorption
variable {I : Type*}

theorem freeWord_eq_one_iff_reduces (l : List (I × Bool)) :
    FreeGroup.mk l = 1 ↔ FreeGroup.Red l [] := by
  constructor
  · intro h
    change FreeGroup.mk l = FreeGroup.mk [] at h
    obtain ⟨r, hl, hr⟩ := FreeGroup.Red.exact.mp h
    have he := FreeGroup.Red.nil_iff.mp hr
    subst r
    exact hl
  · intro h
    exact FreeGroup.Red.exact.mpr ⟨[], h, FreeGroup.Red.refl⟩

theorem freeWord_identity_delete_pair (l : List (I × Bool)) (hne : l ≠ [])
    (h : FreeGroup.mk l = 1) :
    ∃ (u v : List (I × Bool)) (i : I) (s : Bool),
      l = u ++ (i,s) :: (i,!s) :: v ∧ FreeGroup.mk (u ++ v) = 1 := by
  have hr := (freeWord_eq_one_iff_reduces l).mp h
  rcases hr.cases_head with he | ⟨r, hstep, htail⟩
  · exact False.elim (hne he)
  · cases hstep with
    | not => exact ⟨_, _, _, _, rfl, (freeWord_eq_one_iff_reduces _).mpr htail⟩

theorem paired_labels_delete_pair [DecidableEq I]
    (u v : List (I × Bool)) (i : I) (s : Bool)
    (hpair : ∀ j ∈ (u ++ (i,s) :: (i,!s) :: v).map Prod.fst,
      (u ++ (i,s) :: (i,!s) :: v).count (j,true) = 1 ∧
      (u ++ (i,s) :: (i,!s) :: v).count (j,false) = 1) :
    (∀ x ∈ u ++ v, x.1 ≠ i) ∧
      (∀ j ∈ (u ++ v).map Prod.fst,
        (u ++ v).count (j,true) = 1 ∧ (u ++ v).count (j,false) = 1) := by
  have hi := hpair i (by simp)
  have hz : (u ++ v).count (i,true) = 0 ∧ (u ++ v).count (i,false) = 0 := by
    cases s <;> simp [List.count_append] at hi ⊢ <;> omega
  have hnot : ∀ x ∈ u ++ v, x.1 ≠ i := by
    rintro ⟨j,t⟩ hx he
    dsimp at he
    subst j
    have hp := List.count_pos_iff.mpr hx
    cases t <;> simp_all
  refine ⟨hnot, ?_⟩
  intro j hj
  have hjfull : j ∈ (u ++ (i,s) :: (i,!s) :: v).map Prod.fst := by
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hj ⊢
    tauto
  have hji : j ≠ i := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
    exact hnot x hx
  have h := hpair j hjfull
  simpa [List.count_append, hji, Ne.symm hji] using h

/-- A certificate obtained by inserting adjacent inverse pairs with fresh labels. -/
inductive DistinctPairCancellation : List (I × Bool) → Prop
  | nil : DistinctPairCancellation []
  | insert (u v : List (I × Bool)) (i : I) (s : Bool)
      (rest : DistinctPairCancellation (u ++ v))
      (fresh : ∀ x ∈ u ++ v, x.1 ≠ i) :
      DistinctPairCancellation (u ++ (i,s) :: (i,!s) :: v)

theorem distinctPairCancellation_eq_one {l : List (I × Bool)}
    (h : DistinctPairCancellation l) : FreeGroup.mk l = 1 := by
  induction h with
  | nil => rfl
  | insert u v i s rest fresh ih =>
    apply (freeWord_eq_one_iff_reduces _).mpr
    exact FreeGroup.Red.trans FreeGroup.Red.Step.not.to_red
      ((freeWord_eq_one_iff_reduces _).mp ih)

theorem paired_identity_distinct_cancellation [DecidableEq I] (l : List (I × Bool))
    (hid : FreeGroup.mk l = 1)
    (hpair : ∀ i ∈ l.map Prod.fst, l.count (i,true) = 1 ∧ l.count (i,false) = 1) :
    DistinctPairCancellation l := by
  by_cases hnil : l = []
  · subst l
    exact .nil
  · obtain ⟨u,v,i,s,he,hrest⟩ := freeWord_identity_delete_pair l hnil hid
    subst l
    obtain ⟨hfresh,hpairRest⟩ := paired_labels_delete_pair u v i s hpair
    exact .insert u v i s (paired_identity_distinct_cancellation (u ++ v) hrest hpairRest) hfresh
termination_by l.length
decreasing_by simp_all only [List.length_append, List.length_cons]; omega

theorem paired_identity_iff_distinct_cancellation [DecidableEq I] (l : List (I × Bool))
    (hpair : ∀ i ∈ l.map Prod.fst, l.count (i,true) = 1 ∧ l.count (i,false) = 1) :
    FreeGroup.mk l = 1 ↔ DistinctPairCancellation l :=
  ⟨fun h => paired_identity_distinct_cancellation l h hpair, distinctPairCancellation_eq_one⟩

theorem balanced_maximal_identity_cancellation [DecidableEq I] (l : List (I × Bool))
    (hbalance : ∀ i, signedDegree l i = 0)
    (hlen : 2 * (l.map Prod.fst).toFinset.card = l.length)
    (hid : FreeGroup.mk l = 1) : DistinctPairCancellation l :=
  paired_identity_distinct_cancellation l hid
    (fun i hi => balanced_maximal_support_counts l hbalance hlen i hi)

theorem signedWordEval_eq_lift_mk {G : Type*} [Group G] (z : I → G)
    (l : List (I × Bool)) : signedWordEval z l = FreeGroup.lift z (FreeGroup.mk l) := by
  induction l with
  | nil => simp [signedWordEval, FreeGroup.lift_mk]
  | cons a l ih =>
    rcases a with ⟨i,s⟩
    cases s <;> simp_all [signedWordEval, FreeGroup.lift_mk]

theorem free_paired_relation_iff_cancellation {G : Type*} [Group G] [DecidableEq I]
    (z : I → G) (hz : Function.Injective (FreeGroup.lift z)) (l : List (I × Bool))
    (hpair : ∀ i ∈ l.map Prod.fst, l.count (i,true) = 1 ∧ l.count (i,false) = 1) :
    signedWordEval z l = 1 ↔ DistinctPairCancellation l := by
  have he : signedWordEval z l = 1 ↔ FreeGroup.mk l = 1 := by
    rw [signedWordEval_eq_lift_mk]
    constructor
    · intro h
      apply hz
      simpa only [map_one] using h
    · intro h
      rw [h, map_one]
  exact he.trans (paired_identity_iff_distinct_cancellation l hpair)

end CStarAbsorption
