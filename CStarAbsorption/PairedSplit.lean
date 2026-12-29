import CStarAbsorption.FirstPairDecomposition

/-! # Paired occurrence counts in the first-return decomposition -/
namespace CStarAbsorption
variable {I : Type*} [DecidableEq I]

theorem freeWord_identity_counts (l : List (I × Bool)) (h : FreeGroup.mk l = 1)
    (j : I) : l.count (j,true) = l.count (j,false) := by
  have hr := (freeWord_eq_one_iff_reduces l).mp h
  clear h
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => simp
  | @head a c hs ht ih =>
    cases hs with
    | @not u v i s =>
      by_cases he : j = i
      · subst j
        cases s <;> simp_all [List.count_append] <;> omega
      · cases s <;> simpa [List.count_append, he, Ne.symm he] using ih

theorem paired_append_identity_left (u v : List (I × Bool))
    (hu : FreeGroup.mk u = 1)
    (hp : ∀ j ∈ (u ++ v).map Prod.fst,
      (u ++ v).count (j,true) = 1 ∧ (u ++ v).count (j,false) = 1)
    (j : I) (hj : j ∈ u.map Prod.fst) :
    u.count (j,true) = 1 ∧ u.count (j,false) = 1 := by
  have he := freeWord_identity_counts u hu j
  have hpos := List.count_pos_iff.mpr hj
  rw [label_count_eq_signed_counts] at hpos
  have hb := hp j (by simp [hj])
  simp only [List.count_append] at hb
  omega

theorem paired_append_identity_right (u v : List (I × Bool))
    (hv : FreeGroup.mk v = 1)
    (hp : ∀ j ∈ (u ++ v).map Prod.fst,
      (u ++ v).count (j,true) = 1 ∧ (u ++ v).count (j,false) = 1)
    (j : I) (hj : j ∈ v.map Prod.fst) :
    v.count (j,true) = 1 ∧ v.count (j,false) = 1 := by
  apply paired_append_identity_left v u hv
  · intro k hk
    have hb := hp k (by simpa [or_comm] using hk)
    simpa [List.count_append, List.count_cons, Nat.add_comm] using hb
  · exact hj

theorem paired_append_identity_disjoint (u v : List (I × Bool))
    (hu : FreeGroup.mk u = 1) (hv : FreeGroup.mk v = 1)
    (hp : ∀ j ∈ (u ++ v).map Prod.fst,
      (u ++ v).count (j,true) = 1 ∧ (u ++ v).count (j,false) = 1) :
    ∀ j ∈ u.map Prod.fst, j ∉ v.map Prod.fst := by
  intro j hj hk
  have hleft := paired_append_identity_left u v hu hp j hj
  have hright := paired_append_identity_right u v hv hp j hk
  have hfull := hp j (by simp [hj])
  simp only [List.count_append] at hfull
  omega

theorem paired_first_partner_split (i : I) (s : Bool) (l : List (I × Bool))
    (hid : FreeGroup.mk ((i,s) :: l) = 1)
    (hp : ∀ j ∈ ((i,s) :: l).map Prod.fst,
      ((i,s) :: l).count (j,true) = 1 ∧ ((i,s) :: l).count (j,false) = 1) :
    ∃ u v, l = u ++ (i,!s) :: v ∧ FreeGroup.mk u = 1 ∧ FreeGroup.mk v = 1 ∧
      (∀ x ∈ u ++ v, x.1 ≠ i) ∧
      (∀ j ∈ u.map Prod.fst, u.count (j,true) = 1 ∧ u.count (j,false) = 1) ∧
      (∀ j ∈ v.map Prod.fst, v.count (j,true) = 1 ∧ v.count (j,false) = 1) ∧
      (∀ j ∈ u.map Prod.fst, j ∉ v.map Prod.fst) := by
  obtain ⟨u, v, rfl, hu, hv⟩ := freeWord_first_partner i s l hid
  have hperm : ∀ j ∈ (u ++ (i,s) :: (i,!s) :: v).map Prod.fst,
      (u ++ (i,s) :: (i,!s) :: v).count (j,true) = 1 ∧
      (u ++ (i,s) :: (i,!s) :: v).count (j,false) = 1 := by
    intro j hj
    have hb := hp j (by simpa [or_comm, or_left_comm, or_assoc] using hj)
    simpa [List.count_append, List.count_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hb
  obtain ⟨hfresh, hrest⟩ := paired_labels_delete_pair u v i s hperm
  exact ⟨u, v, rfl, hu, hv, hfresh, paired_append_identity_left u v hu hrest,
    paired_append_identity_right u v hv hrest, paired_append_identity_disjoint u v hu hv hrest⟩

omit [DecidableEq I] in
theorem fresh_partner_split_unique (u v u' v' : List (I × Bool)) (i : I) (s : Bool)
    (hfresh : ∀ x ∈ u ++ v, x.1 ≠ i)
    (he : u ++ (i,s) :: v = u' ++ (i,s) :: v') : u = u' ∧ v = v' := by
  have hu : (i,s) ∉ u := fun h => hfresh (i,s) (List.mem_append_left v h) rfl
  have hv : (i,s) ∉ v := fun h => hfresh (i,s) (List.mem_append_right u h) rfl
  have h := (List.append_cons_inj_of_notMem hu hv).mp he
  exact ⟨h.1, h.2.2⟩

end CStarAbsorption
